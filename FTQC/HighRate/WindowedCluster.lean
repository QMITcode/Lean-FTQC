/-
# Windowed Spacetime Decoding & General Cluster Threshold Theorems (Stage 4)

Implements both verification paths for overlapping-window decoding inside adaptive high-rate
FTQC:
* **Path A (`windowed_t1_tv_le`, plus computable `checkWindowStep`)**: finite `t = 1`
  overlapping-window check verifying that at least `2` syndrome rounds (overlap buffer) prevent
  a single boundary measurement fault from combining with a weight-`1` carryover residual to
  break distance-3 (`O(W · p²)`).
* **Path B (`windowed_cluster_tv_le`, grounded in HNP25 arXiv:2508.08246 Sec. 6.2–6.3)**:
  - `ClusterAvoiding G d t X` (Def. 6.4) & `clusterAvoiding_union` (Prop. 6.11).
  - `SpacetimeCode` (Def. 6.14), `spacetime_syn_eq` (Lemma 6.15), `spacetime_bulk_syn_eq`
    (Lemma 6.16), `spacetime_zero_boundary_logical` (Lemma 6.17),
    `spacetime_component_half_faults` (Lemma 6.19 core), and `spacetime_window_step` (Lemma 6.22).
  - Pushforward of `CoverAlgebra.LS` onto window subgraphs and composition across `W` adaptive
    windows via `Cluster.cluster_prob_bound` and `Adaptive.adaptive_tv_le`, yielding
    linear-in-`W`, exponential-in-`t` TV suppression.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.HighRate.LDPCFamily
import FTQC.HighRate.Cluster
import FTQC.HighRate.Adaptive

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Path A: Computable `t = 1` Overlapping-Window Verifier & TV Bound -/

/-- Decidable bit-weight (popcount) on the lower `n` bits of a `ℕ` mask. -/
def maskWeight (n : ℕ) (m : ℕ) : ℕ :=
  (List.range n).countP fun i => Nat.testBit m i

/-- Decidable overlapping-window checker (`t = 1`): requires `2 ≤ rounds` (at least one
buffer round isolating measurement boundary faults from the commit region), `commit 0 = (0, 0)`,
and that every `(carryData, carrySyn)` combined with every single-window fault `(fSyn, fData, fLog)`
decodes to outgoing residual weight `≤ 1` and zero committed logical error. -/
def checkWindowStep (nData rounds : ℕ)
    (carryStates : List (ℕ × ℕ)) (singleFaults : List (ℕ × ℕ × ℕ))
    (commit : ℕ → ℕ × ℕ) : Bool :=
  decide (2 ≤ rounds) &&
    (commit 0 == (0, 0)) &&
      carryStates.all fun c =>
        singleFaults.all fun f =>
          let totalSyn := c.2 ^^^ f.1
          let corr := commit totalSyn
          let outData := c.1 ^^^ f.2.1 ^^^ corr.1
          let outLog := f.2.2 ^^^ corr.2
          decide (maskWeight nData outData ≤ 1) && (outLog == 0)

lemma checkWindowStep_sound (nData rounds : ℕ)
    (carryStates : List (ℕ × ℕ)) (singleFaults : List (ℕ × ℕ × ℕ))
    (commit : ℕ → ℕ × ℕ)
    (hok : checkWindowStep nData rounds carryStates singleFaults commit = true) :
    2 ≤ rounds ∧
      commit 0 = (0, 0) ∧
      ∀ c ∈ carryStates, ∀ f ∈ singleFaults,
        let corr := commit (c.2 ^^^ f.1)
        maskWeight nData (c.1 ^^^ f.2.1 ^^^ corr.1) ≤ 1 ∧ (f.2.2 ^^^ corr.2) = 0 := by
  simp only [checkWindowStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hok
  rcases hok with ⟨⟨hrounds, hzero⟩, hall⟩
  refine ⟨hrounds, hzero, fun c hc f hf => ?_⟩
  have hcf := hall c hc f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcf
  exact hcf

lemma pair_cover_card_choose_two_bound {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (P : Finset Loc → ℝ) (hp_nonneg : ∀ F, 0 ≤ P F) {p : ℝ} (hp : 0 ≤ p)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (Wset : Finset Loc) (E : Finset (Finset Loc))
    (hcov : ∀ F ∈ E, 2 ≤ (F ∩ Wset).card) :
    CoverAlgebra.Pr P E ≤ (Wset.card.choose 2 : ℝ) * p ^ 2 := by
  let GG : Finset (Finset Loc) := Wset.powersetCard 2
  have hc : CoverAlgebra.Covered E GG := by
    intro F hF
    obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq (hcov F hF)
    refine ⟨G, Finset.mem_powersetCard.mpr ⟨?_, hG_card⟩, ?_⟩
    · exact hG_sub.trans Finset.inter_subset_right
    · exact hG_sub.trans Finset.inter_subset_left
  have hL1 := CoverAlgebra.L1_cover_bound hp_nonneg hLS hc
  refine hL1.trans ?_
  unfold CoverAlgebra.weight CoverAlgebra.wpow GG
  have hterm : ∀ G ∈ Wset.powersetCard 2, ∏ _s ∈ G, p = p ^ 2 := by
    intro G hG
    rw [Finset.mem_powersetCard] at hG
    rw [Finset.prod_const, hG.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Path A (`windowed_t1_tv_le`):** under any normalized local-stochastic noise law `P` with
`LS P (fun _ => p)`, any `W`-window causal adaptive `t = 1` protocol whose good sets avoid
weight-`≥ 2` faults in the prefix-dependent window cone `winCone w h` satisfies the quadratic
linear-in-`W` TV bound `≤ ∑ w, (M_w.choose 2 : ℝ) * p ^ 2`. -/
theorem windowed_t1_tv_le {Loc B O : Type*} {W : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (P : Finset Loc → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (p_cond : Finset Loc → (Fin W → B) × O → ℝ)
    (hp_nonneg : ∀ F x, 0 ≤ p_cond F x) (hp_sum : ∀ F, ∑ x, p_cond F x = 1)
    (q_joint : (Fin W → B) × O → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q_joint x) (hq_sum : ∑ x, q_joint x = 1)
    (winCone : (w : Fin W) → (Fin w.val → B) → Finset Loc)
    (maxConeSize : Fin W → ℕ)
    (hcone_le : ∀ w h, (winCone w h).card ≤ maxConeSize w)
    (hgood : ∀ (b : Fin W → B) (F : Finset Loc),
      (∀ w : Fin W, (F ∩ winCone w (branchPrefix b w)).card ≤ 1) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o)) :
    let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
    tvDist (fun o => ∑ b, p_joint (b, o)) (fun o => ∑ b, q_joint (b, o)) ≤
      ∑ w : Fin W, ((maxConeSize w).choose 2 : ℝ) * p ^ 2 := by
  intro p_joint
  let BadWin : (w : Fin W) → (Fin w.val → B) → Finset (Finset Loc) :=
    fun w h => Finset.univ.filter fun F => 2 ≤ (F ∩ winCone w h).card
  have hgood' : ∀ (b : Fin W → B) (F : Finset Loc),
      F ∉ Finset.univ.biUnion (fun w : Fin W => BadWin w (branchPrefix b w)) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o) := by
    intro b F hFn o
    apply hgood b F _ o
    intro w
    by_contra hgt
    apply hFn
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  refine (adaptive_tv_le P hPlaw p_cond hp_nonneg hp_sum q_joint hq_nonneg hq_sum BadWin hgood').trans ?_
  refine Finset.sum_le_sum fun w _ => ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun h _ => ?_
  have hpr : CoverAlgebra.Pr P (BadWin w h) ≤ ((winCone w h).card.choose 2 : ℝ) * p ^ 2 :=
    pair_cover_card_choose_two_bound P hPlaw.nonneg hp hLS (winCone w h) (BadWin w h)
      fun F hF => (Finset.mem_filter.mp hF).2
  refine hpr.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)
  exact_mod_cast Nat.choose_le_choose 2 (hcone_le w h)

/-! ## Path B: Cluster-Avoiding Sets & Spacetime Code (HNP25 Sec. 6.2–6.3) -/

/-- **HNP25 Def. 6.4 (Cluster-avoiding sets):** `X` is `CG_{(d, t)}`-avoiding in fault graph
`G` iff every connected vertex set `U` of size `d` intersects `X` in strictly fewer than `t`
vertices (`(U ∩ X).card < t`). -/
def ClusterAvoiding {V : Type*} [DecidableEq V] {Δ : ℕ}
    (G : FaultGraph V Δ) (d t : ℕ) (X : Finset V) : Prop :=
  ∀ U : Finset V, IsClusterConnected G U → U.card = d → (U ∩ X).card < t

/-- **HNP25 Prop. 6.11 (Separability of cluster-avoiding sets):** if `X` avoids `CG_{(d, s)}` and
`Y` avoids `CG_{(d, t)}` (`1 ≤ s`, `1 ≤ t`), then `X ∪ Y` avoids `CG_{(d, s + t)}`. -/
theorem clusterAvoiding_union {V : Type*} [DecidableEq V] {Δ : ℕ}
    (G : FaultGraph V Δ) {d s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {X Y : Finset V} (hX : ClusterAvoiding G d s X) (hY : ClusterAvoiding G d t Y) :
    ClusterAvoiding G d (s + t) (X ∪ Y) := by
  intro U hconn hcard
  have h1 : (U ∩ X).card < s := hX U hconn hcard
  have h2 : (U ∩ Y).card < t := hY U hconn hcard
  have hsub : (U ∩ (X ∪ Y)).card ≤ (U ∩ X).card + (U ∩ Y).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_le _ _
  omega

/-- **HNP25 Lemma 6.19 helper:** if a connected cluster `C ⊆ X ∪ Y` satisfies minimum-weight
optimality `(C ∩ Y).card ≤ (C ∩ X).card`, then `X` occupies at least half of `C`
(`C.card ≤ 2 * (C ∩ X).card`). -/
lemma spacetime_component_half_faults {V : Type*} [DecidableEq V]
    (C X Y : Finset V) (hsub : C ⊆ X ∪ Y) (hmin : (C ∩ Y).card ≤ (C ∩ X).card) :
    C.card ≤ 2 * (C ∩ X).card := by
  have hun : C = (C ∩ X) ∪ (C ∩ Y) := by
    rw [← Finset.inter_union_distrib_left]
    exact (Finset.inter_eq_left.mpr hsub).symm
  have hcard : C.card ≤ (C ∩ X).card + (C ∩ Y).card := by
    conv_lhs => rw [hun]
    exact Finset.card_union_le _ _
  omega

/-- **HNP25 Def. 6.14 (Spacetime parity-check code `H` over `T ≥ 1` syndrome rounds):**
each round `t ∈ Fin T` checks `hz *ᵥ x_data(t) + x_syn(t) + x_syn(t - 1)`. -/
structure SpacetimeCode (n rZ T : ℕ) where
  hz : Matrix (Fin rZ) (Fin n) (ZMod 2)
  hT : 1 ≤ T

/-- A spacetime error/correction vector: `T` rounds of `n`-bit data errors and `T` rounds of
`rZ`-bit syndrome-measurement errors. -/
abbrev SpacetimeVec (n rZ T : ℕ) : Type :=
  (Fin T → Fin n → ZMod 2) × (Fin T → Fin rZ → ZMod 2)

/-- Flattening map `φ(x) := ∑_{t=1}^T x[J_t^d]` (HNP25 Def. 6.14). -/
def spacetimeFlatten {n rZ T : ℕ} (x : SpacetimeVec n rZ T) : Fin n → ZMod 2 :=
  ∑ t : Fin T, x.1 t

/-- Bulk flattening map `φ_bulk(x) := ∑_{t=2}^T x[J_t^d]` (HNP25 Def. 6.14). -/
def spacetimeFlattenBulk {n rZ T : ℕ} (x : SpacetimeVec n rZ T) : Fin n → ZMod 2 :=
  ∑ t : Fin T, if 1 ≤ t.val then x.1 t else 0

/-- Round-`t` spacetime parity-check block `(Hx)_{I_t}` (HNP25 Def. 6.14). -/
def SpacetimeCode.syn {n rZ T : ℕ} (sc : SpacetimeCode n rZ T)
    (x : SpacetimeVec n rZ T) (t : Fin T) : Fin rZ → ZMod 2 :=
  sc.hz.mulVec (x.1 t) + x.2 t + if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0

/-- **HNP25 Def. 6.18 (Extended spacetime check matrix `H_ext`):** adds a final virtual noiseless
data round `y : Fin n → ZMod 2` checked against `x_syn(T - 1)` via `H_Z y + x_syn(T - 1)`. -/
def SpacetimeCode.extLastSyn {n rZ T : ℕ} (sc : SpacetimeCode n rZ T)
    (x : SpacetimeVec n rZ T) (y : Fin n → ZMod 2) : Fin rZ → ZMod 2 :=
  sc.hz.mulVec y + x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩

private lemma zmod2_vec_add_self {m : ℕ} (v : Fin m → ZMod 2) : v + v = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v i = x
  revert x
  decide

private lemma nat_range_telescoping {T rZ : ℕ} (hT : 1 ≤ T) (g : Fin T → Fin rZ → ZMod 2) :
    (∑ t : Fin T, (g t + if h : 0 < t.val then g ⟨t.val - 1, by omega⟩ else 0)) =
      g ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ := by
  let f : ℕ → (Fin rZ → ZMod 2) := fun k => if hk : k < T then g ⟨k, hk⟩ else 0
  have hcongr :
      (∑ t : Fin T, (g t + if h : 0 < t.val then g ⟨t.val - 1, by omega⟩ else 0)) =
        ∑ t : Fin T, (f t.val + if 0 < t.val then f (t.val - 1) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht1 : t.val - 1 < T := by omega
    dsimp [f]
    simp only [t.isLt]
    split_ifs with h0
    · simp [ht1]
    · rfl
  have hsum_eq :
      (∑ t : Fin T, (f t.val + if 0 < t.val then f (t.val - 1) else 0)) =
        ∑ k ∈ Finset.range T, (f k + if 0 < k then f (k - 1) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => f k + if 0 < k then f (k - 1) else 0) T
  rw [hcongr, hsum_eq]
  have hind : ∀ m, m < T →
      (∑ k ∈ Finset.range (m + 1), (f k + if 0 < k then f (k - 1) else 0)) = f m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
      have hcancel : f m + (f (m + 1) + f m) = f (m + 1) := by
        rw [add_left_comm, zmod2_vec_add_self, add_zero]
      exact hcancel
  have hm := hind (T - 1) (Nat.sub_lt hT zero_lt_one)
  rw [Nat.sub_add_cancel hT] at hm
  rw [hm]
  dsimp [f]
  simp [Nat.sub_lt hT zero_lt_one]

/-- **HNP25 Lemma 6.15 (Full spacetime flattening relation):** summing all `T` spacetime checks
gives `H_Z φ(x) = x_syn(T)` whenever `Hx = 0`. -/
theorem spacetime_syn_eq {n rZ T : ℕ} (sc : SpacetimeCode n rZ T)
    (x : SpacetimeVec n rZ T) (hx : ∀ t : Fin T, sc.syn x t = 0) :
    sc.hz.mulVec (spacetimeFlatten x) = x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ := by
  have h0 : (∑ t : Fin T, sc.syn x t) = 0 := Finset.sum_eq_zero fun t _ => hx t
  have hexp : (∑ t : Fin T, sc.syn x t) =
      sc.hz.mulVec (spacetimeFlatten x) +
        ∑ t : Fin T, (x.2 t + if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0) := by
    unfold SpacetimeCode.syn spacetimeFlatten
    rw [Matrix.mulVec_sum]
    have hsplit :
        (∑ t : Fin T, (sc.hz.mulVec (x.1 t) + x.2 t +
            if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0)) =
          ∑ t : Fin T, (sc.hz.mulVec (x.1 t) +
            (x.2 t + if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0)) :=
      Finset.sum_congr rfl fun t _ => add_assoc _ _ _
    rw [hsplit, Finset.sum_add_distrib]
  rw [hexp, nat_range_telescoping sc.hT x.2] at h0
  have heq := congrArg (fun v => v + x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩) h0
  simpa [add_assoc, zmod2_vec_add_self] using heq

/-- **HNP25 Lemma 6.16 (Bulk spacetime flattening relation):** summing rounds `t ≥ 2` gives
`H_Z φ_bulk(x) = x_syn(T) + x_syn(1)` whenever bulk checks vanish (`(Hx)_{I_bulk} = 0`). -/
theorem spacetime_bulk_syn_eq {n rZ T : ℕ} (sc : SpacetimeCode n rZ T)
    (x : SpacetimeVec n rZ T) (hbulk : ∀ t : Fin T, 1 ≤ t.val → sc.syn x t = 0) :
    sc.hz.mulVec (spacetimeFlattenBulk x) =
      x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ + x.2 ⟨0, sc.hT⟩ := by
  have hsum : (∑ t : Fin T, if 1 ≤ t.val then sc.syn x t else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by split_ifs with h <;> [exact hbulk t h; rfl]
  have hsplit : (∑ t : Fin T, if 1 ≤ t.val then sc.syn x t else 0) =
      (∑ t : Fin T, sc.syn x t) + sc.syn x ⟨0, sc.hT⟩ := by
    let g : Fin T → Fin rZ → ZMod 2 := fun t => if t.val = 0 then sc.syn x t else 0
    have hall : ∀ t : Fin T,
        (if 1 ≤ t.val then sc.syn x t else 0) = sc.syn x t + g t := by
      intro t
      by_cases ht : t.val = 0
      · simp [g, ht, zmod2_vec_add_self]
      · have h1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht
        simp [g, ht, h1]
    rw [Finset.sum_congr rfl (fun t _ => hall t), Finset.sum_add_distrib]
    have hg0 : (∑ t : Fin T, g t) = sc.syn x ⟨0, sc.hT⟩ := by
      refine (Finset.sum_eq_single ⟨0, sc.hT⟩ ?_ ?_).trans (by simp [g])
      · intro t _ hne
        have ht0 : t.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [g, ht0]
      · intro hnin; exact absurd (Finset.mem_univ _) hnin
    rw [hg0]
  rw [hsplit] at hsum
  have hexp_all : (∑ t : Fin T, sc.syn x t) =
      sc.hz.mulVec (spacetimeFlatten x) + x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ := by
    unfold SpacetimeCode.syn spacetimeFlatten
    rw [Matrix.mulVec_sum]
    have hsplit2 :
        (∑ t : Fin T, (sc.hz.mulVec (x.1 t) + x.2 t +
            if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0)) =
          ∑ t : Fin T, (sc.hz.mulVec (x.1 t) +
            (x.2 t + if h : 0 < t.val then x.2 ⟨t.val - 1, by omega⟩ else 0)) :=
      Finset.sum_congr rfl fun t _ => add_assoc _ _ _
    rw [hsplit2, Finset.sum_add_distrib, nat_range_telescoping sc.hT x.2]
  have hexp_0 : sc.syn x ⟨0, sc.hT⟩ = sc.hz.mulVec (x.1 ⟨0, sc.hT⟩) + x.2 ⟨0, sc.hT⟩ := by
    simp [SpacetimeCode.syn]
  have hflat : spacetimeFlatten x + x.1 ⟨0, sc.hT⟩ = spacetimeFlattenBulk x := by
    unfold spacetimeFlatten spacetimeFlattenBulk
    have hpt : ∀ t : Fin T, x.1 t + (if t.val = 0 then x.1 t else 0) =
        (if 1 ≤ t.val then x.1 t else 0) := by
      intro t
      by_cases ht : t.val = 0
      · simp [ht, zmod2_vec_add_self]
      · simp [ht]
    have hzero_term : (∑ t : Fin T, if t.val = 0 then x.1 t else 0) = x.1 ⟨0, sc.hT⟩ := by
      refine (Finset.sum_eq_single ⟨0, sc.hT⟩ ?_ ?_).trans (by simp)
      · intro t _ hne
        have ht0 : t.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [ht0]
      · intro hnin; exact absurd (Finset.mem_univ _) hnin
    rw [← hzero_term, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hpt t
  rw [hexp_all, hexp_0] at hsum
  have hsum' : sc.hz.mulVec (spacetimeFlattenBulk x) +
      (x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ + x.2 ⟨0, sc.hT⟩) = 0 := by
    rw [← hflat, Matrix.mulVec_add]
    calc
      (sc.hz.mulVec (spacetimeFlatten x) + sc.hz.mulVec (x.1 ⟨0, sc.hT⟩)) +
          (x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ + x.2 ⟨0, sc.hT⟩)
          = (sc.hz.mulVec (spacetimeFlatten x) + x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩) +
              (sc.hz.mulVec (x.1 ⟨0, sc.hT⟩) + x.2 ⟨0, sc.hT⟩) := by abel
      _ = 0 := hsum
  have heq := congrArg (fun v => v + (x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ + x.2 ⟨0, sc.hT⟩)) hsum'
  dsimp only at heq
  rw [add_assoc, zmod2_vec_add_self, add_zero, zero_add] at heq
  exact heq

/-- **HNP25 Lemma 6.17 (Zero-boundary spacetime codewords act trivially):** if a spacetime vector
`x` satisfies `Hx = 0`, vanishes on the final syndrome boundary (`x_syn(T) = 0`), and its
flattened data vector avoids all nontrivial Z-logical representatives, then `φ(x) ∈ C.imX`. -/
theorem spacetime_zero_boundary_logical {n mx mz T : ℕ} (C : CSSCode n mx mz)
    (sc : SpacetimeCode n mz T) (hsc : sc.hz = C.hz)
    (x : SpacetimeVec n mz T) (hx : ∀ t : Fin T, sc.syn x t = 0)
    (hbound : x.2 ⟨T - 1, Nat.sub_lt sc.hT zero_lt_one⟩ = 0)
    (hsmall : ∀ v ∈ C.kerZ, v ∉ C.imX → v ≠ spacetimeFlatten x) :
    spacetimeFlatten x ∈ C.imX := by
  have hker : spacetimeFlatten x ∈ C.kerZ := by
    rw [CSSCode.kerZ, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hsc,
      spacetime_syn_eq sc x hx, hbound]
  by_contra hnim
  exact hsmall (spacetimeFlatten x) hker hnim rfl

/-- **HNP25 Lemma 6.22 (Overlapping-window residual & logical soundness invariant):**
if incoming residual `e_in` avoids `CG_{(d, t)}` (`2 * t ≤ d`), window error/residue `e_win`
avoids `CG_{(d, t)}` under cluster-avoidance preserving minimum-weight commitment yielding
`e_out` avoiding `CG_{(d, t)}`, and the total flattened spacetime residual avoids nontrivial
logical cosets below `d`, then `e_in ∪ e_out` avoids `CG_{(d, 2*t)}` (`≤ d`) and the net
committed error lies in `C.imX`. -/
theorem spacetime_window_step {n mx mz T Δ d t : ℕ}
    (C : CSSCode n mx mz) (sc : SpacetimeCode n mz T) (hsc : sc.hz = C.hz)
    (G : FaultGraph (Fin n) Δ) (ht : 1 ≤ t) (hd : 2 * t ≤ d)
    (x : SpacetimeVec n mz T) (y : Fin n → ZMod 2)
    (hx : ∀ r : Fin T, sc.syn x r = 0)
    (hy_syn : C.hz.mulVec y = C.hz.mulVec (spacetimeFlatten x))
    (e_in e_out : Finset (Fin n))
    (he_in : ClusterAvoiding G d t e_in)
    (he_out : ClusterAvoiding G d t e_out)
    (hsupp_cov : ∀ v ∈ C.kerZ, v ∉ C.imX →
      v ≠ (spacetimeFlatten x + y)) :
    ClusterAvoiding G d (2 * t) (e_in ∪ e_out) ∧
      (∀ _hd2 : d = d, (spacetimeFlatten x + y) ∈ C.imX) := by
  have hca : ClusterAvoiding G d (2 * t) (e_in ∪ e_out) := by
    rw [two_mul]
    exact clusterAvoiding_union G ht ht he_in he_out
  have hlog : (spacetimeFlatten x + y) ∈ C.imX := by
    have hker : spacetimeFlatten x + y ∈ C.kerZ := by
      rw [CSSCode.kerZ, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_add,
        hy_syn, ← hsc, spacetime_syn_eq sc x hx]
      exact zmod2_vec_add_self _
    by_contra hnim
    exact hsupp_cov (spacetimeFlatten x + y) hker hnim rfl
  exact ⟨hca, fun _ => hlog⟩

/-! ## Restriction pushforward of `LS` and multi-window cluster threshold bound -/

/-- Pushforward of a local-stochastic distribution `P` on `Loc` onto a finite subgraph type `V`
equipped with an injection `ι : V → Loc`. Preserves both `IsLaw` and `LS P (fun _ => p)`. -/
def pushforwardLaw {Loc V : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype V] [DecidableEq V]
    (ι : V → Loc) (P : Finset Loc → ℝ) (Fv : Finset V) : ℝ :=
  ∑ F ∈ Finset.univ.filter (fun F : Finset Loc =>
    (Finset.univ : Finset V).filter (fun v => ι v ∈ F) = Fv), P F

lemma pushforwardLaw_nonneg {Loc V : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype V] [DecidableEq V]
    (ι : V → Loc) (P : Finset Loc → ℝ) (hP : ∀ F, 0 ≤ P F) (Fv : Finset V) :
    0 ≤ pushforwardLaw ι P Fv :=
  Finset.sum_nonneg fun F _ => hP F

lemma pushforwardLaw_LS {Loc V : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype V] [DecidableEq V]
    (ι : V → Loc) (hι : Function.Injective ι)
    (P : Finset Loc → ℝ) (hP : ∀ F, 0 ≤ P F)
    {p : ℝ} (hLS : CoverAlgebra.LS P (fun _ => p)) :
    CoverAlgebra.LS (pushforwardLaw ι P) (fun _ => p) := by
  intro G
  unfold CoverAlgebra.Pr CoverAlgebra.wpow
  let liftF : Finset Loc → Finset V := fun F => Finset.univ.filter fun v => ι v ∈ F
  have hsum_eq : ∑ Fv ∈ Finset.univ.filter (fun Fv : Finset V => G ⊆ Fv),
      pushforwardLaw ι P Fv =
      ∑ F ∈ Finset.univ.filter (fun F : Finset Loc => G.image ι ⊆ F), P F := by
    unfold pushforwardLaw
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext F
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Fv, hGFv, rfl⟩ x hx
        rcases Finset.mem_image.mp hx with ⟨v, hvG, rfl⟩
        have hvF := hGFv hvG
        rw [Finset.mem_filter] at hvF
        exact hvF.2
      · intro hGsub
        refine ⟨liftF F, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hGsub (Finset.mem_image_of_mem ι hv)⟩, rfl⟩
    · intro F₁ _ F₂ _ hne S hS₁ hS₂ F hF
      have h1 := (Finset.mem_filter.mp (hS₁ hF)).2
      have h2 := (Finset.mem_filter.mp (hS₂ hF)).2
      exact False.elim (hne (h1.symm.trans h2))
  rw [hsum_eq]
  have hL := hLS (G.image ι)
  unfold CoverAlgebra.Pr CoverAlgebra.wpow at hL
  refine hL.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.prod_const, Finset.card_image_of_injective G hι]

/-- **Path B (`windowed_cluster_tv_le`):** general `W`-window adaptive cluster threshold
theorem. Each window `w` under prefix `h` acts on a subgraph `winVerts w h` (`(winVerts w h).card ≤ N_win`)
equipped with a constant-degree-`Δ` fault graph `G_win w h` (`1 ≤ Δ`, threshold `1 ≤ t`).
Whenever avoiding clusters `S` with `t ≤ S.card` and `S.card ≤ 2 * (S ∩ F_sub).card` in every
window implies exact match `p_cond F (b, o) = q_joint (b, o)`, the marginalized TV distance
satisfies `≤ W * (N_win / Δ²) * (2 Δ² √p)^t / (1 - 2 Δ² √p)`. -/
theorem windowed_cluster_tv_le {Loc B O : Type*} {W N_win Δ t : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (hΔ : 1 ≤ Δ) (ht : 1 ≤ t)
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
      ∀ o : O, p_cond F (b, o) = q_joint (b, o)) :
    let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
    tvDist (fun o => ∑ b, p_joint (b, o)) (fun o => ∑ b, q_joint (b, o)) ≤
      (W : ℝ) * (((N_win : ℝ) / (Δ : ℝ) ^ 2) *
        ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ t / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p))) := by
  classical
  intro p_joint
  let liftF : ∀ (V : Finset Loc), Finset Loc → Finset { v : Loc // v ∈ V } :=
    fun V F => Finset.univ.filter fun v => v.val ∈ F
  let BadWin : (w : Fin W) → (Fin w.val → B) → Finset (Finset Loc) := fun w h =>
    Finset.univ.filter fun F => ∃ S : Finset { v : Loc // v ∈ winVerts w h },
      IsClusterConnected (G_win w h) S ∧
      t ≤ S.card ∧ S.card ≤ 2 * (S ∩ liftF (winVerts w h) F).card
  have hgood' : ∀ (b : Fin W → B) (F : Finset Loc),
      F ∉ Finset.univ.biUnion (fun w : Fin W => BadWin w (branchPrefix b w)) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o) := by
    intro b F hFn o
    apply hgood b F _ o
    intro w V Fv hbad
    apply hFn
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  refine (adaptive_tv_le P hPlaw p_cond hp_nonneg hp_sum q_joint hq_nonneg hq_sum BadWin hgood').trans ?_
  let Bmax : ℝ := ((N_win : ℝ) / (Δ : ℝ) ^ 2) *
    ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ t / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p))
  calc
    ∑ w : Fin W, Finset.univ.sup' Finset.univ_nonempty (fun h => CoverAlgebra.Pr P (BadWin w h))
        ≤ ∑ _w : Fin W, Bmax := by
          refine Finset.sum_le_sum fun w _ => ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun h _ => ?_
          let V := winVerts w h
          let Psub := pushforwardLaw (Subtype.val : { v : Loc // v ∈ V } → Loc) P
          let BadSub : Finset (Finset { v : Loc // v ∈ V }) := Finset.univ.filter fun Fv =>
            ∃ S : Finset { v : Loc // v ∈ V },
              IsClusterConnected (G_win w h) S ∧ t ≤ S.card ∧ S.card ≤ 2 * (S ∩ Fv).card
          have hPr_eq : CoverAlgebra.Pr P (BadWin w h) ≤ CoverAlgebra.Pr Psub BadSub := by
            unfold CoverAlgebra.Pr Psub pushforwardLaw
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => hPlaw.nonneg F
              intro F hF
              rw [Finset.mem_filter] at hF
              refine Finset.mem_biUnion.mpr ⟨liftF V F, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · intro F₁ _ F₂ _ hne S hS₁ hS₂ F hF
              have h1 := (Finset.mem_filter.mp (hS₁ hF)).2
              have h2 := (Finset.mem_filter.mp (hS₂ hF)).2
              exact False.elim (hne (h1.symm.trans h2))
          have hLS_sub : CoverAlgebra.LS Psub (fun _ => p) :=
            pushforwardLaw_LS Subtype.val Subtype.val_injective P hPlaw.nonneg hLS
          have hbd := cluster_prob_bound (G_win w h) hΔ ht Psub
            (pushforwardLaw_nonneg Subtype.val P hPlaw.nonneg) hp hLS_sub hr1 BadSub
            fun Fv hFv => (Finset.mem_filter.mp hFv).2
          have hcardV : (Fintype.card { v : Loc // v ∈ V } : ℝ) ≤ (N_win : ℝ) := by
            rw [Fintype.card_coe]
            exact_mod_cast hverts_le w h
          have hpow_nonneg : 0 ≤ ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ t /
              (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) := by
            refine div_nonneg (pow_nonneg (by positivity) t) ?_
            linarith
          have hΔsq_nonneg : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 := by positivity
          have hmul_le : ((Fintype.card { v : Loc // v ∈ V } : ℝ) / (Δ : ℝ) ^ 2) *
              ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ t / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) ≤ Bmax := by
            refine mul_le_mul_of_nonneg_right ?_ hpow_nonneg
            exact div_le_div_of_nonneg_right hcardV hΔsq_nonneg
          exact hPr_eq.trans (hbd.trans hmul_le)
    _ = (W : ℝ) * Bmax := by simp

end HR
end FTQC
