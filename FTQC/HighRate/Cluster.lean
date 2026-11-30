/-
# Fault-Graph Cluster Decomposition, Lattice Animals, and Parallel LDPC Schedules (Section 7.2)

Implements Monograph Lemmas 7.2, 7.3, and Theorem 7.4 together with a greedy
`(r + c - 1)`-edge-colored parallel syndrome-extraction schedule for `(r, c)`-LDPC
CSS codes (`O(r + c)` depth, `O(n)` locations, `peakLiveQubits ≤ n + max mx mz`,
and constant fault-graph degree `Δ = O((r + c)^2)` independent of block length):

* `FaultGraph`, `IsClusterConnected`, `ConnSetsFrom`, `animals_card_le` (Lemma 7.3).
* `LinearFaultSystem`, `bad_has_faulty_cluster` (Lemma 7.2).
* `cluster_prob_bound`, `cluster_tv_bound` (Theorem 7.4).
* `greedyEdgeColor`, `parallelCSSSyndromeCirc`, `parallelCSSSyndromeCirc_valid`,
  `parallelCSSSyndromeCirc_cxok`, `parallelCSSSyndromeCirc_peakLive_le`,
  and concrete instantiation on `hgpHamming58` (`[[58, 16, 3]]`).
-/
import Mathlib
import FTQC.HighRate.DistanceCert
import FTQC.HighRate.HGP

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Bounded-degree fault graphs and lattice animals (Monograph Lemma 7.3) -/

section LatticeAnimals

/-- Finite graph on vertex set `V` of maximum out-degree at most `Δ`, witnessed by an explicit
neighbor table `step : V → Fin Δ → V`. -/
structure FaultGraph (V : Type*) (Δ : ℕ) where
  adj : V → V → Prop
  symm : ∀ {u w}, adj u w → adj w u
  step : V → Fin Δ → V
  step_spec : ∀ {u w}, adj u w → ∃ i : Fin Δ, step u i = w

/-- Walk inside vertex subset `S` in `G`. -/
inductive InSubsetPath {V : Type*} {Δ : ℕ} (G : FaultGraph V Δ) (S : Finset V) :
    V → V → Prop where
  | refl {x : V} : x ∈ S → InSubsetPath G S x x
  | step {x y z : V} : x ∈ S → G.adj x y → InSubsetPath G S y z → InSubsetPath G S x z

lemma inSubsetPath_left_mem {V : Type*} {Δ : ℕ} {G : FaultGraph V Δ} {S : Finset V} {x y : V}
    (h : InSubsetPath G S x y) : x ∈ S := by
  cases h with
  | refl hx => exact hx
  | step hx _ _ => exact hx

lemma inSubsetPath_right_mem {V : Type*} {Δ : ℕ} {G : FaultGraph V Δ} {S : Finset V} {x y : V}
    (h : InSubsetPath G S x y) : y ∈ S := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

lemma inSubsetPath_trans {V : Type*} {Δ : ℕ} {G : FaultGraph V Δ} {S : Finset V} {x y z : V}
    (h1 : InSubsetPath G S x y) (h2 : InSubsetPath G S y z) : InSubsetPath G S x z := by
  induction h1 with
  | refl _ => exact h2
  | step hx hadj _ ih => exact InSubsetPath.step hx hadj (ih h2)

lemma inSubsetPath_symm {V : Type*} {Δ : ℕ} {G : FaultGraph V Δ} {S : Finset V} {x y : V}
    (h : InSubsetPath G S x y) : InSubsetPath G S y x := by
  induction h with
  | refl hx => exact InSubsetPath.refl hx
  | step hx hadj hrest ih =>
    have hy := inSubsetPath_left_mem hrest
    exact inSubsetPath_trans ih (InSubsetPath.step hy (G.symm hadj) (InSubsetPath.refl hx))

lemma inSubsetPath_mono {V : Type*} {Δ : ℕ} {G : FaultGraph V Δ} {S T : Finset V}
    (hST : S ⊆ T) {x y : V} (h : InSubsetPath G S x y) : InSubsetPath G T x y := by
  induction h with
  | refl hx => exact InSubsetPath.refl (hST hx)
  | step hx hadj _ ih => exact InSubsetPath.step (hST hx) hadj ih

/-- A nonempty vertex set `S` is connected in `G` if every pair in `S` is linked by an `S`-path. -/
def IsClusterConnected {V : Type*} {Δ : ℕ} (G : FaultGraph V Δ) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ S, InSubsetPath G S u w

section AnimalsClassical

open Classical

/-- The connected component of `u` inside `R` induces a connected subgraph. -/
lemma inSubsetPath_component {V : Type*} {Δ : ℕ} [DecidableEq V]
    (G : FaultGraph V Δ) (R : Finset V) (a b : V) (h : InSubsetPath G R a b) :
    InSubsetPath G (R.filter fun z => InSubsetPath G R a z) a b := by
  suffices hgen : ∀ x y : V, InSubsetPath G R x y → InSubsetPath G R a x →
      InSubsetPath G (R.filter fun z => InSubsetPath G R a z) x y from
    hgen a b h (InSubsetPath.refl (inSubsetPath_left_mem h))
  intro x y hxy hax
  induction hxy with
  | @refl x hx => exact InSubsetPath.refl (Finset.mem_filter.mpr ⟨hx, hax⟩)
  | @step x y' z hx hadj hrest ih =>
    have hy'R : y' ∈ R := inSubsetPath_left_mem hrest
    have hay' : InSubsetPath G R a y' :=
      inSubsetPath_trans hax (InSubsetPath.step hx hadj (InSubsetPath.refl hy'R))
    exact InSubsetPath.step (Finset.mem_filter.mpr ⟨hx, hax⟩) hadj (ih hay')

lemma isClusterConnected_component {V : Type*} {Δ : ℕ} [DecidableEq V]
    (G : FaultGraph V Δ) (R : Finset V) {u : V} (hu : u ∈ R) :
    IsClusterConnected G (R.filter fun z => InSubsetPath G R u z) := by
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, InSubsetPath.refl hu⟩⟩, fun a ha b hb => ?_⟩
  rw [Finset.mem_filter] at ha hb
  exact inSubsetPath_trans
    (inSubsetPath_symm (inSubsetPath_component G R u a ha.2))
    (inSubsetPath_component G R u b hb.2)

private lemma path_last_exit_dichotomy {V : Type*} {Δ : ℕ} [DecidableEq V]
    (G : FaultGraph V Δ) (S : Finset V) (v x y : V)
    (h : InSubsetPath G S x y) (hy : y ≠ v) :
    InSubsetPath G (S.erase v) x y ∨
      ∃ u ∈ S.erase v, G.adj v u ∧ InSubsetPath G (S.erase v) u y := by
  induction h with
  | @refl a ha =>
    exact Or.inl (InSubsetPath.refl (Finset.mem_erase.mpr ⟨hy, ha⟩))
  | @step a b c ha hadj hbc ih =>
    rcases ih hy with hsub | hex
    · by_cases hav : a = v
      · subst hav
        exact Or.inr ⟨b, inSubsetPath_left_mem hsub, hadj, hsub⟩
      · exact Or.inl (InSubsetPath.step (Finset.mem_erase.mpr ⟨hav, ha⟩) hadj hsub)
    · exact Or.inr hex

private lemma path_avoiding_component {V : Type*} {Δ : ℕ} [DecidableEq V]
    (G : FaultGraph V Δ) (S : Finset V) (v u : V)
    (w y : V) (h : InSubsetPath G (S.erase v) w y)
    (hy : y ∉ (S.erase v).filter fun z => InSubsetPath G (S.erase v) u z) :
    InSubsetPath G ((S.erase v) \ ((S.erase v).filter fun z => InSubsetPath G (S.erase v) u z)) w y := by
  let S1 := (S.erase v).filter fun z => InSubsetPath G (S.erase v) u z
  change y ∉ S1 at hy
  change InSubsetPath G ((S.erase v) \ S1) w y
  induction h with
  | @refl a ha =>
    exact InSubsetPath.refl (Finset.mem_sdiff.mpr ⟨ha, hy⟩)
  | @step a b c ha hadj hbc ih =>
    have hb_not : b ∉ S1 := by
      intro hbS1
      apply hy
      simp only [S1, Finset.mem_filter] at hbS1 ⊢
      exact ⟨inSubsetPath_right_mem hbc, inSubsetPath_trans hbS1.2 hbc⟩
    have ha_not : a ∉ S1 := by
      intro haS1
      apply hb_not
      simp only [S1, Finset.mem_filter] at haS1 ⊢
      exact ⟨inSubsetPath_left_mem hbc,
        inSubsetPath_trans haS1.2 (InSubsetPath.step ha hadj (InSubsetPath.refl (inSubsetPath_left_mem hbc)))⟩
    exact InSubsetPath.step (Finset.mem_sdiff.mpr ⟨ha, ha_not⟩) hadj (ih hy)

/-- Execution of a walk of direction indices from `v`: `(visitedVertices, endpoint)`. -/
def walkVisits {V : Type*} [DecidableEq V] {Δ : ℕ} (G : FaultGraph V Δ) (v : V) (w : List (Fin Δ)) :
    Finset V × V :=
  w.foldl (fun p i => let nxt := G.step p.2 i; (insert nxt p.1, nxt)) ({v}, v)

lemma walkVisits_foldl_shift {V : Type*} [DecidableEq V] {Δ : ℕ} (G : FaultGraph V Δ)
    (w : List (Fin Δ)) (A : Finset V) (x : V) (hx : x ∈ A) :
    w.foldl (fun p i => let nxt := G.step p.2 i; (insert nxt p.1, nxt)) (A, x) =
      (A ∪ (walkVisits G x w).1, (walkVisits G x w).2) := by
  induction w generalizing A x with
  | nil =>
    simp only [List.foldl_nil, walkVisits, Prod.mk.injEq, and_true]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun he => he ▸ hx)⟩
  | cons i is ih =>
    simp only [walkVisits, List.foldl_cons] at ih ⊢
    rw [ih (insert (G.step x i) A) (G.step x i) (Finset.mem_insert_self _ _)]
    rw [ih (insert (G.step x i) {x}) (G.step x i) (Finset.mem_insert_self _ _)]
    ext z
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (rfl | hzA) | hz <;> tauto,
             fun h => by rcases h with hzA | (rfl | rfl) | hz <;> tauto⟩
    · rfl

lemma walkVisits_end_mem {V : Type*} [DecidableEq V] {Δ : ℕ} (G : FaultGraph V Δ)
    (v : V) (w : List (Fin Δ)) : (walkVisits G v w).2 ∈ (walkVisits G v w).1 := by
  suffices h : ∀ (l : List (Fin Δ)) (A : Finset V) (x : V), x ∈ A →
      (l.foldl (fun p i => let nxt := G.step p.2 i; (insert nxt p.1, nxt)) (A, x)).2 ∈
      (l.foldl (fun p i => let nxt := G.step p.2 i; (insert nxt p.1, nxt)) (A, x)).1 from
    h w {v} v (Finset.mem_singleton_self v)
  intro l
  induction l with
  | nil => intro A x hx; exact hx
  | cons i is ih =>
    intro A x _
    exact ih (insert (G.step x i) A) (G.step x i) (Finset.mem_insert_self _ _)

lemma walkVisits_append {V : Type*} [DecidableEq V] {Δ : ℕ} (G : FaultGraph V Δ)
    (v : V) (w1 w2 : List (Fin Δ)) :
    walkVisits G v (w1 ++ w2) =
      ( (walkVisits G v w1).1 ∪ (walkVisits G (walkVisits G v w1).2 w2).1,
        (walkVisits G (walkVisits G v w1).2 w2).2 ) := by
  unfold walkVisits
  rw [List.foldl_append]
  exact walkVisits_foldl_shift G w2 _ _ (walkVisits_end_mem G v w1)

private lemma walkVisits_singleton {V : Type*} [DecidableEq V] {Δ : ℕ}
    (G : FaultGraph V Δ) (v : V) (i : Fin Δ) :
    walkVisits G v [i] = ({G.step v i, v}, G.step v i) := by
  simp [walkVisits]

private lemma exists_adj_of_ge_two {V : Type*} {Δ : ℕ} [DecidableEq V]
    {G : FaultGraph V Δ} {S : Finset V} (hconn : IsClusterConnected G S)
    {v : V} (hv : v ∈ S) (hcard : 2 ≤ S.card) :
    ∃ u ∈ S.erase v, G.adj v u := by
  have hne : (S.erase v).Nonempty := by
    have : 0 < (S.erase v).card := by
      rw [Finset.card_erase_of_mem hv]; omega
    exact Finset.card_pos.mp this
  obtain ⟨x, hx⟩ := hne
  rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
  rcases path_last_exit_dichotomy G S v v x (hconn.2 v hv x hxS) hxv with hbad | hex
  · exfalso
    have hmem := inSubsetPath_left_mem hbad
    rw [Finset.mem_erase] at hmem
    exact hmem.1 rfl
  · rcases hex with ⟨u, hu, hadj, _⟩
    exact ⟨u, hu, hadj⟩

private lemma exists_closed_walk_of_connected {V : Type*} {Δ : ℕ} [DecidableEq V]
    (G : FaultGraph V Δ) :
    ∀ s : ℕ, 1 ≤ s → ∀ v : V, ∀ S : Finset V,
      v ∈ S → S.card = s → IsClusterConnected G S →
      ∃ w : List (Fin Δ), w.length = 2 * (s - 1) ∧
        (walkVisits G v w).1 = S ∧ (walkVisits G v w).2 = v := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 v S hv hcard hconn
    by_cases hs2 : s < 2
    · have hs_eq : s = 1 := by omega
      subst hs_eq
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      subst ha
      simp only [Finset.mem_singleton] at hv
      subst hv
      exact ⟨[], rfl, by simp [walkVisits], rfl⟩
    · have hs_ge : 2 ≤ s := by omega
      obtain ⟨u, hu, hadj⟩ := exists_adj_of_ge_two hconn hv (hcard ▸ hs_ge)
      have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
      have huS : u ∈ S := (Finset.mem_erase.mp hu).2
      let S1 : Finset V := (S.erase v).filter fun z => InSubsetPath G (S.erase v) u z
      let S2 : Finset V := insert v ((S.erase v) \ S1)
      have hS1_sub : S1 ⊆ S.erase v := Finset.filter_subset _ _
      have huS1 : u ∈ S1 := Finset.mem_filter.mpr ⟨hu, InSubsetPath.refl hu⟩
      have hvS1 : v ∉ S1 := fun h => (Finset.mem_erase.mp (hS1_sub h)).1 rfl
      have hvS2 : v ∈ S2 := Finset.mem_insert_self _ _
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rw [Finset.mem_insert, Finset.mem_sdiff] at ha2
        rcases ha2 with rfl | ha2
        · exact hvS1 ha1
        · exact ha2.2 ha1
      have hunion : S1 ∪ S2 = S := by
        ext a
        simp only [Finset.mem_union, S2, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro (ha1 | (rfl | ⟨ha_er, _⟩))
          · exact (Finset.mem_erase.mp (hS1_sub ha1)).2
          · exact hv
          · exact (Finset.mem_erase.mp ha_er).2
        · intro ha
          by_cases hav : a = v
          · subst hav; right; left; rfl
          · have ha_er : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hav, ha⟩
            by_cases ha1 : a ∈ S1
            · left; exact ha1
            · right; right; exact ⟨ha_er, ha1⟩
      have hsum_card : S1.card + S2.card = s := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
      have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨u, huS1⟩
      have hS2_pos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨v, hvS2⟩
      have hS1_lt : S1.card < s := by omega
      have hS2_lt : S2.card < s := by omega
      have hconn1 : IsClusterConnected G S1 :=
        isClusterConnected_component G (S.erase v) hu
      have hconn2 : IsClusterConnected G S2 := by
        refine ⟨⟨v, hvS2⟩, fun a ha b hb => ?_⟩
        have reach_v : ∀ x ∈ S2, InSubsetPath G S2 v x := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_sdiff] at hx
          rcases hx with rfl | ⟨hx_er, hx_not⟩
          · exact InSubsetPath.refl hvS2
          · have hxv : x ≠ v := (Finset.mem_erase.mp hx_er).1
            rcases path_last_exit_dichotomy G S v v x (hconn.2 v hv x (Finset.mem_erase.mp hx_er).2) hxv with
              hbad | ⟨w, hw_er, hvw, hwx⟩
            · exfalso
              have hm := inSubsetPath_left_mem hbad
              rw [Finset.mem_erase] at hm
              exact hm.1 rfl
            · have hS2_wx := path_avoiding_component G S v u w x hwx hx_not
              have hwS2 : InSubsetPath G S2 w x :=
                inSubsetPath_mono (Finset.subset_insert _ _) hS2_wx
              exact InSubsetPath.step hvS2 hvw hwS2
        exact inSubsetPath_trans (inSubsetPath_symm (reach_v a ha)) (reach_v b hb)
      obtain ⟨w1, hw1_len, hw1_vis, hw1_end⟩ := ih S1.card hS1_lt hS1_pos u S1 huS1 rfl hconn1
      obtain ⟨w2, hw2_len, hw2_vis, hw2_end⟩ := ih S2.card hS2_lt hS2_pos v S2 hvS2 rfl hconn2
      obtain ⟨i, hi⟩ := G.step_spec hadj
      obtain ⟨j, hj⟩ := G.step_spec (G.symm hadj)
      refine ⟨[i] ++ w1 ++ [j] ++ w2, ?_, ?_, ?_⟩
      · simp [hw1_len, hw2_len]; omega
      · rw [walkVisits_append, walkVisits_append, walkVisits_append, walkVisits_singleton, hi]
        dsimp only
        rw [hw1_vis, hw1_end, walkVisits_singleton, hj]
        dsimp only
        rw [hw2_vis, ← hunion]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (((hz | hz1) | hz') | hz2)
          · rcases hz with rfl | rfl
            · exact Or.inl huS1
            · exact Or.inr hvS2
          · exact Or.inl hz1
          · rcases hz' with rfl | rfl
            · exact Or.inr hvS2
            · exact Or.inl huS1
          · exact Or.inr hz2
        · rintro (hz1 | hz2)
          · exact Or.inl (Or.inl (Or.inr hz1))
          · exact Or.inr hz2
      · rw [walkVisits_append, walkVisits_append, walkVisits_append, walkVisits_singleton, hi]
        dsimp only
        rw [hw1_end, walkVisits_singleton, hj]
        dsimp only
        rw [hw2_end]

/-- Connected vertex sets of size `s` containing `v`. -/
noncomputable def ConnSetsFrom {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : FaultGraph V Δ) (v : V) (s : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun S =>
    v ∈ S ∧ S.card = s ∧ IsClusterConnected G S

/-- **Counting connected sets (Monograph Lemma 7.3):** in a graph of degree `≤ Δ`, the number of
connected sets of size `s ≥ 1` containing a fixed vertex `v` is at most `Δ ^ (2 * (s - 1))`. -/
theorem animals_card_le {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}
    (G : FaultGraph V Δ) (v : V) {s : ℕ} (hs : 1 ≤ s) :
    (ConnSetsFrom G v s).card ≤ Δ ^ (2 * (s - 1)) := by
  let f : (Fin (2 * (s - 1)) → Fin Δ) → Finset V :=
    fun w => (walkVisits G v (List.ofFn w)).1
  have hsub : ConnSetsFrom G v s ⊆ Finset.univ.image f := by
    intro S hS
    rw [ConnSetsFrom, Finset.mem_filter] at hS
    rcases hS.2 with ⟨hv, hcard, hconn⟩
    obtain ⟨w, hwlen, hwvis, _⟩ := exists_closed_walk_of_connected G s hs v S hv hcard hconn
    let fn : Fin (2 * (s - 1)) → Fin Δ := fun idx => w[idx.val]'(by omega)
    refine Finset.mem_image.mpr ⟨fn, Finset.mem_univ _, ?_⟩
    have hof : List.ofFn fn = w := List.ext_get (by simp [hwlen]) (fun i h1 h2 => by
      simp [fn])
    dsimp only [f]
    rw [hof, hwvis]
  calc
    (ConnSetsFrom G v s).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * (s - 1)) → Fin Δ)).card := Finset.card_image_le
    _ = Δ ^ (2 * (s - 1)) := by simp

end AnimalsClassical

end LatticeAnimals

/-! ## Fault-graph cluster decomposition under minimum-weight decoding (Monograph Lemma 7.2) -/

section ClusterDecomposition

/-- Support of an insertion vector `σ : L → A`. -/
noncomputable def insSupp {L A : Type*} [Fintype L] [DecidableEq A] [Zero A] (σ : L → A) : Finset L :=
  Finset.univ.filter fun l => σ l ≠ 0

/-- Restriction of an insertion vector `σ : L → A` to subset `S : Finset L`. -/
noncomputable def insRestrict {L A : Type*} [Zero A] (S : Finset L) (σ : L → A) : L → A :=
  by classical exact fun l => if l ∈ S then σ l else 0

lemma insRestrict_add {L A : Type*} [AddCommGroup A] (S : Finset L) (σ τ : L → A) :
    insRestrict S (σ + τ) = insRestrict S σ + insRestrict S τ := by
  classical
  funext l; simp only [insRestrict, Pi.add_apply]; split_ifs <;> simp

lemma insRestrict_sub {L A : Type*} [AddCommGroup A] (S : Finset L) (σ τ : L → A) :
    insRestrict S (σ - τ) = insRestrict S σ - insRestrict S τ := by
  classical
  funext l; simp only [insRestrict, Pi.sub_apply]; split_ifs <;> simp

lemma insSupp_restrict_subset {L A : Type*} [Fintype L] [DecidableEq A] [Zero A]
    (S : Finset L) (σ : L → A) :
    insSupp (insRestrict S σ) ⊆ S := by
  classical
  intro l hl
  rw [insSupp, Finset.mem_filter] at hl
  by_contra hns
  exact hl.2 (by simp [insRestrict, hns])

/-- Linear fault-and-detector model with bounded-degree fault graph `G` and circuit distance `d`. -/
structure LinearFaultSystem (L Det Log A : Type*)
    [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A] (Δ d : ℕ) where
  G : FaultGraph L Δ
  syn : (L → A) →+ (Det → ZMod 2)
  logical : (L → A) →+ (Log → ZMod 2)
  detSupp : Det → Finset L
  syn_local : ∀ (j : Det) (σ τ : L → A), (∀ l ∈ detSupp j, σ l = τ l) → syn σ j = syn τ j
  det_clique : ∀ (j : Det), ∀ l1 ∈ detSupp j, ∀ l2 ∈ detSupp j, l1 ≠ l2 → G.adj l1 l2
  dist_ge : ∀ γ : L → A, syn γ = 0 → logical γ ≠ 0 → d ≤ (insSupp γ).card

/-- Minimum-weight property for a decoder output `τ` given observed syndrome `syn σ`. -/
def IsMinWtChoice {L Det Log A : Type*}
    [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A] {Δ d : ℕ}
    (sys : LinearFaultSystem L Det Log A Δ d) (σ τ : L → A) : Prop :=
  sys.syn τ = sys.syn σ ∧ ∀ τ' : L → A, sys.syn τ' = sys.syn σ → (insSupp τ).card ≤ (insSupp τ').card

section DecompClassical

open Classical

lemma mem_detSupp_all_in_comp {L Det Log A : Type*}
    [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A] {Δ d : ℕ}
    (sys : LinearFaultSystem L Det Log A Δ d) (U : Finset L) (u : L)
    (j : Det) (hmeet : (sys.detSupp j ∩ (U.filter fun z => InSubsetPath sys.G U u z)).Nonempty)
    {l : L} (hlU : l ∈ U) (hlj : l ∈ sys.detSupp j) :
    l ∈ U.filter fun z => InSubsetPath sys.G U u z := by
  obtain ⟨l0, hl0⟩ := hmeet
  simp only [Finset.mem_inter, Finset.mem_filter] at hl0
  rcases hl0 with ⟨hl0j, hl0U, hpath⟩
  by_cases heq : l0 = l
  · subst heq; exact Finset.mem_filter.mpr ⟨hl0U, hpath⟩
  · have hadj : sys.G.adj l0 l := sys.det_clique j l0 hl0j l hlj heq
    exact Finset.mem_filter.mpr ⟨hlU,
      inSubsetPath_trans hpath (InSubsetPath.step hl0U hadj (InSubsetPath.refl hlU))⟩

lemma syn_restrict_comp_eq {L Det Log A : Type*}
    [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A] {Δ d : ℕ}
    (sys : LinearFaultSystem L Det Log A Δ d) (U : Finset L) (u : L)
    (δ : L → A) (hδU : insSupp δ ⊆ U) (j : Det) :
    sys.syn (insRestrict (U.filter fun z => InSubsetPath sys.G U u z) δ) j =
      if (sys.detSupp j ∩ (U.filter fun z => InSubsetPath sys.G U u z)).Nonempty then sys.syn δ j else 0 := by
  let S := U.filter fun z => InSubsetPath sys.G U u z
  change sys.syn (insRestrict S δ) j = if (sys.detSupp j ∩ S).Nonempty then sys.syn δ j else 0
  split_ifs with hmeet
  · refine sys.syn_local j (insRestrict S δ) δ fun l hlj => ?_
    by_cases hlS : l ∈ S
    · simp [insRestrict, hlS]
    · simp only [insRestrict, hlS, ↓reduceIte]
      symm
      by_contra hnz
      have hlU : l ∈ U := hδU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      exact hlS (mem_detSupp_all_in_comp sys U u j hmeet hlU hlj)
  · have hzero : sys.syn (insRestrict S δ) j = sys.syn 0 j := by
      refine sys.syn_local j (insRestrict S δ) 0 fun l hlj => ?_
      have hlS : l ∉ S := fun hs => hmeet ⟨l, Finset.mem_inter.mpr ⟨hlj, hs⟩⟩
      simp [insRestrict, hlS]
    rw [hzero, map_zero, Pi.zero_apply]

lemma comp_sum_eq_self {L A : Type*} [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A]
    {Δ : ℕ} (G : FaultGraph L Δ) (U : Finset L) (γ : L → A) (hγU : insSupp γ ⊆ U) :
    let comp := fun u : L => U.filter fun z => InSubsetPath G U u z
    let comps := U.image comp
    (∑ S ∈ comps, insRestrict S γ) = γ := by
  intro comp comps
  funext l
  rw [Finset.sum_apply]
  by_cases hlU : l ∈ U
  · have hl_in : comp l ∈ comps := Finset.mem_image_of_mem comp hlU
    rw [Finset.sum_eq_single (comp l)]
    · have hll : l ∈ comp l := Finset.mem_filter.mpr ⟨hlU, InSubsetPath.refl hlU⟩
      simp [insRestrict, hll]
    · intro S hS hne
      by_cases hlS : l ∈ S
      · exfalso
        rw [Finset.mem_image] at hS
        rcases hS with ⟨u, _, rfl⟩
        apply hne
        ext z
        simp only [comp, Finset.mem_filter] at hlS ⊢
        exact ⟨fun hz => ⟨hz.1, inSubsetPath_trans (inSubsetPath_symm hlS.2) hz.2⟩,
               fun hz => ⟨hz.1, inSubsetPath_trans hlS.2 hz.2⟩⟩
      · simp [insRestrict, hlS]
    · intro hbad; exact absurd hl_in hbad
  · have hγ0 : γ l = 0 := by
      by_contra hnz
      exact hlU (hγU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
    rw [hγ0]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.mem_image] at hS
    rcases hS with ⟨u, _, rfl⟩
    have hl_not : l ∉ comp u := fun h => hlU (Finset.mem_filter.mp h).1
    simp [insRestrict, hl_not]

/-- **Clusters (Monograph Lemma 7.2):** If an insertion `σ` supported on `F` causes a
minimum-weight syndrome decoder choice `τ` to misdecode (`logical τ ≠ logical σ`), then some
connected subset `S` of `G` satisfies `d ≤ S.card` and `S.card ≤ 2 * (S ∩ F).card`. -/
theorem bad_has_faulty_cluster {L Det Log A : Type*}
    [Fintype L] [DecidableEq L] [AddCommGroup A] [DecidableEq A] {Δ d : ℕ}
    (sys : LinearFaultSystem L Det Log A Δ d) {σ τ : L → A} {F : Finset L}
    (hsupp : insSupp σ ⊆ F) (hmin : IsMinWtChoice sys σ τ)
    (hfail : sys.logical τ ≠ sys.logical σ) :
    ∃ S : Finset L, IsClusterConnected sys.G S ∧ d ≤ S.card ∧ S.card ≤ 2 * (S ∩ F).card := by
  let U : Finset L := insSupp σ ∪ insSupp τ
  let γ : L → A := σ - τ
  have hσU : insSupp σ ⊆ U := Finset.subset_union_left
  have hτU : insSupp τ ⊆ U := Finset.subset_union_right
  have hγU : insSupp γ ⊆ U := by
    intro l hl
    rw [insSupp, Finset.mem_filter] at hl
    by_cases hσ0 : σ l = 0
    · by_cases hτ0 : τ l = 0
      · exfalso; apply hl.2; simp [γ, hσ0, hτ0]
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0⟩)
  let comp := fun u : L => U.filter fun z => InSubsetPath sys.G U u z
  let comps := U.image comp
  have hsum_γ : (∑ S ∈ comps, insRestrict S γ) = γ := comp_sum_eq_self sys.G U γ hγU
  have hlog_γ : sys.logical γ ≠ 0 := by
    intro h0
    apply hfail
    have hsub : sys.logical σ - sys.logical τ = 0 := by
      rw [← map_sub]; exact h0
    exact (sub_eq_zero.mp hsub).symm
  have hsum_log : (∑ S ∈ comps, sys.logical (insRestrict S γ)) ≠ 0 := by
    rw [← map_sum, hsum_γ]
    exact hlog_γ
  obtain ⟨S, hScomps, hSlog⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_log
  obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hScomps
  set S := comp u
  refine ⟨S, isClusterConnected_component sys.G U huU, ?_, ?_⟩
  · have hsynS : sys.syn (insRestrict S γ) = 0 := by
      ext j
      rw [syn_restrict_comp_eq sys U u γ hγU j]
      have hsyn_γ : sys.syn γ = 0 := by
        rw [map_sub, hmin.1, sub_self]
      rw [hsyn_γ]
      simp
    have hd := sys.dist_ge (insRestrict S γ) hsynS hSlog
    exact hd.trans (Finset.card_le_card (insSupp_restrict_subset S γ))
  · have hsyneqS : sys.syn (insRestrict S σ) = sys.syn (insRestrict S τ) := by
      ext j
      rw [syn_restrict_comp_eq sys U u σ hσU j,
          syn_restrict_comp_eq sys U u τ hτU j, hmin.1]
    let τ' : L → A := τ - insRestrict S τ + insRestrict S σ
    have hsyn_τ' : sys.syn τ' = sys.syn σ := by
      rw [map_add, map_sub, hsyneqS, sub_add_cancel, hmin.1]
    have hcard_τ : (insSupp τ).card ≤ (insSupp τ').card := hmin.2 τ' hsyn_τ'
    have hpart_τ : (insSupp τ).card = (insSupp τ ∩ S).card + (insSupp τ \ S).card := by
      rw [← Finset.card_sdiff_add_card_inter (insSupp τ) S, Nat.add_comm]
    have hpart_τ' : (insSupp τ').card = (insSupp τ' ∩ S).card + (insSupp τ' \ S).card := by
      rw [← Finset.card_sdiff_add_card_inter (insSupp τ') S, Nat.add_comm]
    have hrest_eq : insSupp τ' \ S = insSupp τ \ S := by
      ext l
      simp only [Finset.mem_sdiff, insSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hl, hns⟩ <;> refine ⟨?_, hns⟩
      · simpa [τ', insRestrict, hns] using hl
      · simpa [τ', insRestrict, hns] using hl
    have hin_eq : insSupp τ' ∩ S = insSupp σ ∩ S := by
      ext l
      simp only [Finset.mem_inter, insSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hl, hs⟩ <;> refine ⟨?_, hs⟩
      · simpa [τ', insRestrict, hs] using hl
      · simpa [τ', insRestrict, hs] using hl
    have hτS_le_σS : (insSupp τ ∩ S).card ≤ (insSupp σ ∩ S).card := by
      rw [hpart_τ, hpart_τ', hrest_eq, hin_eq] at hcard_τ
      omega
    have hSU : S ⊆ U := Finset.filter_subset _ _
    have hS_split : S ⊆ (insSupp σ ∩ S) ∪ (insSupp τ ∩ S) := by
      intro l hlS
      rcases Finset.mem_union.mp (hSU hlS) with hlσ | hlτ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hlσ, hlS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hlτ, hlS⟩)
    have hS_card_le : S.card ≤ 2 * (insSupp σ ∩ S).card := by
      calc
        S.card ≤ ((insSupp σ ∩ S) ∪ (insSupp τ ∩ S)).card := Finset.card_le_card hS_split
        _ ≤ (insSupp σ ∩ S).card + (insSupp τ ∩ S).card := Finset.card_union_le _ _
        _ ≤ (insSupp σ ∩ S).card + (insSupp σ ∩ S).card := Nat.add_le_add_left hτS_le_σS _
        _ = 2 * (insSupp σ ∩ S).card := by omega
    have hσF : insSupp σ ∩ S ⊆ S ∩ F := by
      intro l hl
      rw [Finset.mem_inter] at hl ⊢
      exact ⟨hl.2, hsupp hl.1⟩
    exact hS_card_le.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hσF))

end DecompClassical

end ClusterDecomposition

/-! ## Cluster Probability Bound and Born TV Bound (Monograph Theorem 7.4) -/

section ClusterProbability

open Classical

private lemma sum_biUnion_le_local {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have huni : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact huni.trans (add_le_add le_rfl ih)

private lemma choose_le_two_pow_local (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc
      n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

private lemma geom_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d N : ℕ) :
    (∑ s ∈ Finset.Icc d N, r ^ s) ≤ r ^ d / (1 - r) := by
  by_cases hdN : N < d
  · rw [Finset.Icc_eq_empty_of_lt hdN, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 d) (sub_nonneg.mpr hr1.le)
  · obtain ⟨k, hNk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hdN)
    subst hNk
    have htel : (1 - r) * ∑ s ∈ Finset.Icc d (d + k), r ^ s = r ^ d - r ^ (d + k + 1) := by
      clear hdN
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        ring
      | succ k ih =>
        have hle : d ≤ d + k + 1 := by omega
        rw [show d + (k + 1) = (d + k) + 1 by omega, Finset.sum_Icc_succ_top hle,
            mul_add, ih]
        ring
    rw [le_div_iff₀ (sub_pos.mpr hr1)]
    have hnonneg : 0 ≤ r ^ (d + k + 1) := pow_nonneg hr0 _
    linarith [mul_comm (1 - r) (∑ s ∈ Finset.Icc d (d + k), r ^ s)]

/-- **Cluster probability bound (Monograph Theorem 7.4, probability core):** if every bad
fault set `F ∈ Bad` contains at least half of some `G`-connected cluster `S` of size `≥ d`,
then under any local-stochastic law `P` of weight `p` with `2 * Δ^2 * √p < 1`,
`Pr_P[Bad] ≤ (|L| / Δ^2) * (2 * Δ^2 * √p)^d / (1 - 2 * Δ^2 * √p)`. -/
theorem cluster_prob_bound {L : Type*} [Fintype L] [DecidableEq L] {Δ d : ℕ}
    (G : FaultGraph L Δ) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    (P : Finset L → ℝ) (hP : ∀ F, 0 ≤ P F) {p : ℝ} (hp : 0 ≤ p)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (Bad : Finset (Finset L))
    (hBad : ∀ F ∈ Bad, ∃ S : Finset L, IsClusterConnected G S ∧ d ≤ S.card ∧ S.card ≤ 2 * (S ∩ F).card) :
    CoverAlgebra.Pr P Bad ≤
      ((Fintype.card L : ℝ) / (Δ : ℝ) ^ 2) *
        ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ d / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) := by
  let N := Fintype.card L
  let r : ℝ := 2 * (Δ : ℝ) ^ 2 * Real.sqrt p
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hΔsq_ge : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq1 : Real.sqrt p ≤ 1 := by
    have : 2 * Real.sqrt p ≤ 2 * (Δ : ℝ) ^ 2 * Real.sqrt p := by nlinarith
    linarith
  let GG : Finset (Finset L) :=
    Finset.univ.biUnion fun v : L =>
      (Finset.Icc d N).biUnion fun s =>
        (ConnSetsFrom G v s).biUnion fun S =>
          S.powersetCard ((s + 1) / 2)
  have hcov : CoverAlgebra.Covered Bad GG := by
    intro F hF
    obtain ⟨S, hconn, hSd, hSF⟩ := hBad F hF
    have hSpos : 1 ≤ S.card := hd.trans hSd
    obtain ⟨v, hv⟩ := hconn.1
    have hSN : S.card ≤ N := Finset.card_le_univ S
    have hSmem : S ∈ ConnSetsFrom G v S.card :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl, hconn⟩
    have hk_le : (S.card + 1) / 2 ≤ (S ∩ F).card := by omega
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hk_le
    refine ⟨K, ?_, Finset.Subset.trans hKsub Finset.inter_subset_right⟩
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hSd, hSN⟩, ?_⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨S, hSmem, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hKsub Finset.inter_subset_left, hKcard⟩⟩
  have hPr := CoverAlgebra.L1_cover_bound hP hLS hcov
  have hterm : ∀ v : L, ∀ s ∈ Finset.Icc d N, ∀ S ∈ ConnSetsFrom G v s,
      CoverAlgebra.weight (fun _ : L => p) (S.powersetCard ((s + 1) / 2)) ≤
        (2 : ℝ) ^ s * (Real.sqrt p) ^ s := by
    intro v s hs S hS
    have hs1 : 1 ≤ s := hd.trans (Finset.mem_Icc.mp hs).1
    have hS_card : S.card = s := (Finset.mem_filter.mp hS).2.2.1
    have hw : ∀ K ∈ S.powersetCard ((s + 1) / 2),
        CoverAlgebra.wpow (fun _ : L => p) K = (Real.sqrt p) ^ (2 * ((s + 1) / 2)) := by
      intro K hK
      have hKc : K.card = (s + 1) / 2 := (Finset.mem_powersetCard.mp hK).2
      simp [CoverAlgebra.wpow, hKc, pow_mul, Real.sq_sqrt hp]
    unfold CoverAlgebra.weight
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hS_card]
    have hc_le : (s.choose ((s + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast choose_le_two_pow_local s ((s + 1) / 2)
    have hp_le : (Real.sqrt p) ^ (2 * ((s + 1) / 2)) ≤ (Real.sqrt p) ^ s :=
      pow_le_pow_of_le_one hsq0 hsq1 (by omega)
    exact mul_le_mul hc_le hp_le (pow_nonneg hsq0 _) (by positivity)
  have hsum_v : ∀ v : L, ∀ s ∈ Finset.Icc d N,
      (∑ S ∈ ConnSetsFrom G v s, CoverAlgebra.weight (fun _ : L => p) (S.powersetCard ((s + 1) / 2))) ≤
        (1 / (Δ : ℝ) ^ 2) * r ^ s := by
    intro v s hs
    have hs1 : 1 ≤ s := hd.trans (Finset.mem_Icc.mp hs).1
    have h1 := Finset.sum_le_sum (fun S hS => hterm v s hs S hS)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have ha : ((ConnSetsFrom G v s).card : ℝ) ≤ (Δ : ℝ) ^ (2 * (s - 1)) := by
      exact_mod_cast animals_card_le G v hs1
    have h2 : ((ConnSetsFrom G v s).card : ℝ) * ((2 : ℝ) ^ s * (Real.sqrt p) ^ s) ≤
        (Δ : ℝ) ^ (2 * (s - 1)) * ((2 : ℝ) ^ s * (Real.sqrt p) ^ s) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have heq : (Δ : ℝ) ^ (2 * (s - 1)) * ((2 : ℝ) ^ s * (Real.sqrt p) ^ s) =
        (1 / (Δ : ℝ) ^ 2) * r ^ s := by
      have hsub : 2 * s = 2 + 2 * (s - 1) := by omega
      have hΔ2 : (Δ : ℝ) ^ (2 * s) = (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ (2 * (s - 1)) := by
        rw [hsub, pow_add]
      have hΔne : (Δ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hΔpos.ne'
      simp only [r, mul_pow, ← pow_mul]
      rw [hΔ2]
      field_simp [hΔne]
    exact h1.trans (h2.trans_eq heq)
  have hwt_nonneg : ∀ K : Finset L, 0 ≤ CoverAlgebra.wpow (fun _ : L => p) K := fun K => by
    simp [CoverAlgebra.wpow, pow_nonneg hp]
  have hwt_GG : CoverAlgebra.weight (fun _ : L => p) GG ≤
      ((N : ℝ) / (Δ : ℝ) ^ 2) * (r ^ d / (1 - r)) := by
    unfold CoverAlgebra.weight GG
    calc
      (∑ K ∈ Finset.univ.biUnion _, CoverAlgebra.wpow (fun _ : L => p) K)
          ≤ ∑ v : L, ∑ K ∈ (Finset.Icc d N).biUnion _,
              CoverAlgebra.wpow (fun _ : L => p) K :=
            sum_biUnion_le_local _ _ _ hwt_nonneg
      _ ≤ ∑ v : L, ∑ s ∈ Finset.Icc d N,
              ∑ S ∈ ConnSetsFrom G v s,
                CoverAlgebra.weight (fun _ : L => p) (S.powersetCard ((s + 1) / 2)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc
              (∑ K ∈ (Finset.Icc d N).biUnion _, CoverAlgebra.wpow (fun _ : L => p) K)
                  ≤ ∑ s ∈ Finset.Icc d N, ∑ K ∈ (ConnSetsFrom G v s).biUnion _,
                      CoverAlgebra.wpow (fun _ : L => p) K :=
                    sum_biUnion_le_local _ _ _ hwt_nonneg
              _ ≤ ∑ s ∈ Finset.Icc d N, ∑ S ∈ ConnSetsFrom G v s,
                      CoverAlgebra.weight (fun _ : L => p) (S.powersetCard ((s + 1) / 2)) :=
                    Finset.sum_le_sum fun s _ =>
                      sum_biUnion_le_local _ _ _ hwt_nonneg
      _ ≤ ∑ _v : L, ∑ s ∈ Finset.Icc d N, (1 / (Δ : ℝ) ^ 2) * r ^ s := by
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun s hs => hsum_v v s hs
      _ = (N : ℝ) * ((1 / (Δ : ℝ) ^ 2) * ∑ s ∈ Finset.Icc d N, r ^ s) := by
            simp [Finset.mul_sum, N]
      _ ≤ (N : ℝ) * ((1 / (Δ : ℝ) ^ 2) * (r ^ d / (1 - r))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left (geom_Icc_le (by positivity) hr1 d N) (by positivity)
      _ = ((N : ℝ) / (Δ : ℝ) ^ 2) * (r ^ d / (1 - r)) := by ring
  exact hPr.trans hwt_GG

/-- **Cluster TV Bound (Monograph Theorem 7.4):** combines `bad_has_faulty_cluster`,
`cluster_prob_bound`, and `random_tv_le` for any linear syndrome+readout fault system on a
`CircuitH n` circuit whose `frameH` measurement flips are additive (`prepT`-ordered). -/
theorem cluster_tv_bound {n mS mO Δ d : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (sys : LinearFaultSystem (LocH C) (Fin mS) (Fin mO) (Pat n × Pat n) Δ d)
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    (syn : Pat n → Pat mS) (out : Pat n → Pat mO)
    (dec : Pat mS → Pat mO)
    (hsyn_lin : ∀ u v, syn (u + v) = syn u + syn v)
    (hsyn_ideal : ∀ r0, irunFinalH C r0 () ≠ 0 → syn r0 = 0)
    (hout_lin : ∀ u v, out (u + v) = out u + out v)
    (hdec0 : dec 0 = 0)
    (hsyn_bridge : ∀ (σ : ℕ → Pat n × Pat n),
      sys.syn (fun ℓ' => σ ℓ'.val) = syn (frameH C σ 0 C.locs.length).1)
    (hlog_bridge : ∀ (σ : ℕ → Pat n × Pat n),
      sys.logical (fun ℓ' => σ ℓ'.val) = out (frameH C σ 0 C.locs.length).1)
    (hmin_dec : ∀ (σ : ℕ → Pat n × Pat n),
      ∃ τ : LocH C → Pat n × Pat n,
        IsMinWtChoice sys (fun ℓ' => σ ℓ'.val) τ ∧
        dec (syn (frameH C σ 0 C.locs.length).1) = sys.logical τ)
    {E : Type*} [Fintype E]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0) :
    let D : Pat n → Pat mO := fun r => out r + dec (syn r)
    tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤
      ((C.locs.length : ℝ) / (Δ : ℝ) ^ 2) *
        ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ d / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) := by
  intro D
  let Bad : Finset (Finset (LocH C)) :=
    Finset.univ.filter fun F =>
      ∃ S : Finset (LocH C), IsClusterConnected sys.G S ∧ d ≤ S.card ∧ S.card ≤ 2 * (S ∩ F).card
  have h1 : tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤ CoverAlgebra.Pr P Bad := by
    apply random_tv_le C hC hord P hPlaw adv hadv env0 henv D Bad
    intro F hF σ hσ r0 hr0
    by_contra hne
    have hBadF : F ∈ Bad := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨τ, hmin, hdec_eq⟩ := hmin_dec σ
      have hsupp : insSupp (fun ℓ' : LocH C => σ ℓ'.val) ⊆ F := by
        intro ℓ hℓ
        rw [insSupp, Finset.mem_filter] at hℓ
        by_contra hnF
        exact hℓ.2 ((hσ ℓ.val).1 ℓ.isLt hnF)
      have hlog_ne : sys.logical τ ≠ sys.logical (fun ℓ' => σ ℓ'.val) := by
        intro heq
        apply hne
        have hs0 : syn r0 = 0 := hsyn_ideal r0 hr0
        dsimp only [D]
        rw [hout_lin, hsyn_lin, hs0, zero_add, hdec0, add_zero, hdec_eq, heq,
            hlog_bridge σ, add_assoc, pat_add_self, add_zero]
      exact bad_has_faulty_cluster sys hsupp hmin hlog_ne
    exact absurd hBadF hF
  have h2 := cluster_prob_bound sys.G hΔ hd P hPlaw.nonneg hp hLS hr1 Bad (fun F hF => (Finset.mem_filter.mp hF).2)
  simpa using h1.trans h2

end ClusterProbability

/-! ## Greedy `(r + c - 1)`-edge-colored parallel LDPC CSS extraction schedule -/

section ParallelLDPC

/-- List of nonzero `(row, col)` edges in a binary matrix `H`. -/
def matEdges {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (H i j ≠ 0)).map fun j => (i, j)

lemma mem_matEdges {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (e : Fin m × Fin n) :
    e ∈ matEdges H ↔ H e.1 e.2 ≠ 0 := by
  simp only [matEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩⟩; exact hj
  · intro h; exact ⟨e.1, e.2, h, rfl⟩

lemma nodup_matEdges {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (matEdges H).Nodup := by
  unfold matEdges
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    refine ((List.nodup_finRange n).filter _).map ?_
    intro a b hab
    exact (Prod.ext_iff.mp hab).2
  · have hm := List.nodup_finRange m
    refine hm.imp ?_
    intro a b hab x hx hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨j1, _, h1⟩
    rcases hy with ⟨j2, _, h2⟩
    exact hab (congrArg Prod.fst (h1.trans h2.symm))

/-- Greedy bipartite edge-coloring step assigning a color in `Fin K` not yet used on row `e.1` or col `e.2`. -/
def greedyEdgeStep {m n K : ℕ} (acc : List ((Fin m × Fin n) × Fin K))
    (e : Fin m × Fin n) : List ((Fin m × Fin n) × Fin K) :=
  match (List.finRange K).find? (fun k =>
      !(acc.any fun p => p.2 == k && (p.1.1 == e.1 || p.1.2 == e.2))) with
  | some k => (e, k) :: acc
  | none => acc

/-- Greedy edge coloring table for a binary matrix `H` using `K` colors. -/
def greedyEdgeColorTable {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (K : ℕ) :
    List ((Fin m × Fin n) × Fin K) :=
  (matEdges H).foldl greedyEdgeStep []

private lemma list_map_fst_nodup_eq {α β : Type*} {l : List (α × β)}
    (hn : (l.map Prod.fst).Nodup) {p1 p2 : α × β} (h1 : p1 ∈ l) (h2 : p2 ∈ l)
    (hfst : p1.1 = p2.1) : p1 = p2 := by
  induction l with
  | nil => cases h1
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · rfl
    · exact absurd (hfst ▸ List.mem_map_of_mem (f := Prod.fst) h2') hn.1
    · exact absurd (hfst.symm ▸ List.mem_map_of_mem (f := Prod.fst) h1') hn.1
    · exact ih hn.2 h1' h2'

private structure GreedyInv {m n K : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (acc : List ((Fin m × Fin n) × Fin K)) : Prop where
  edges_nz : ∀ p ∈ acc, H p.1.1 p.1.2 ≠ 0
  keys_nodup : (acc.map Prod.fst).Nodup
  disjoint_row_col : ∀ p1 ∈ acc, ∀ p2 ∈ acc, p1.1 ≠ p2.1 → p1.2 = p2.2 →
    p1.1.1 ≠ p2.1.1 ∧ p1.1.2 ≠ p2.1.2

private lemma greedyInv_nil {m n K : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    GreedyInv H ([] : List ((Fin m × Fin n) × Fin K)) where
  edges_nz _ h := by cases h
  keys_nodup := List.nodup_nil
  disjoint_row_col _ h := by cases h

private lemma row_used_colors_le {m n K r : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hr : ∀ i, rowWeight H i ≤ r) (acc : List ((Fin m × Fin n) × Fin K))
    (hinv : GreedyInv H acc) (e : Fin m × Fin n) (hnin : e ∉ acc.map Prod.fst)
    (he : H e.1 e.2 ≠ 0) :
    ((acc.filter fun p => p.1.1 == e.1).map Prod.snd).toFinset.card ≤ r - 1 := by
  classical
  let sub := acc.filter fun p => p.1.1 == e.1
  let cols : Finset (Fin n) := (sub.map fun p => p.1.2).toFinset
  have hcard1 : ((sub.map Prod.snd).toFinset).card ≤ sub.length := by
    simpa [List.length_map] using List.toFinset_card_le (sub.map Prod.snd)
  have hsub_nodup : sub.Nodup :=
    List.Nodup.of_map Prod.fst (hinv.keys_nodup.sublist (List.Sublist.map _ List.filter_sublist))
  have hmap_nodup : (sub.map fun p => p.1.2).Nodup := by
    refine List.Nodup.map_on ?_ hsub_nodup
    intro p1 hp1 p2 hp2 hcol
    simp only [sub, List.mem_filter] at hp1 hp2
    have hr1 : p1.1.1 = e.1 := beq_iff_eq.mp hp1.2
    have hr2 : p2.1.1 = e.1 := beq_iff_eq.mp hp2.2
    exact list_map_fst_nodup_eq hinv.keys_nodup hp1.1 hp2.1 (Prod.ext (hr1.trans hr2.symm) hcol)
  have hlen_eq : sub.length = cols.card := by
    dsimp [cols]
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have hcols_sub : insert e.2 cols ⊆ Finset.univ.filter (fun j => H e.1 j ≠ 0) := by
    intro j hj
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hjc
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    · simp only [cols, List.mem_toFinset, List.mem_map, sub, List.mem_filter] at hjc
      rcases hjc with ⟨p, ⟨hpacc, hpe⟩, rfl⟩
      have hrp : p.1.1 = e.1 := beq_iff_eq.mp hpe
      have hnz := hinv.edges_nz p hpacc
      rw [hrp] at hnz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
  have he2_nin : e.2 ∉ cols := by
    intro hmem
    simp only [cols, List.mem_toFinset, List.mem_map, sub, List.mem_filter] at hmem
    rcases hmem with ⟨p, ⟨hpacc, hpe⟩, hpc⟩
    have hrp : p.1.1 = e.1 := beq_iff_eq.mp hpe
    have hpeq : p.1 = e := Prod.ext hrp hpc
    exact hnin (hpeq ▸ List.mem_map_of_mem (f := Prod.fst) hpacc)
  have hwt : cols.card + 1 ≤ r := by
    calc
      cols.card + 1 = (insert e.2 cols).card := (Finset.card_insert_of_notMem he2_nin).symm
      _ ≤ rowWeight H e.1 := Finset.card_le_card hcols_sub
      _ ≤ r := hr e.1
  change ((sub.map Prod.snd).toFinset).card ≤ r - 1
  omega

private lemma col_used_colors_le {m n K c : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hc : ∀ j, colWeight H j ≤ c) (acc : List ((Fin m × Fin n) × Fin K))
    (hinv : GreedyInv H acc) (e : Fin m × Fin n) (hnin : e ∉ acc.map Prod.fst)
    (he : H e.1 e.2 ≠ 0) :
    ((acc.filter fun p => p.1.2 == e.2).map Prod.snd).toFinset.card ≤ c - 1 := by
  classical
  let sub := acc.filter fun p => p.1.2 == e.2
  let rows : Finset (Fin m) := (sub.map fun p => p.1.1).toFinset
  have hcard1 : ((sub.map Prod.snd).toFinset).card ≤ sub.length := by
    simpa [List.length_map] using List.toFinset_card_le (sub.map Prod.snd)
  have hsub_nodup : sub.Nodup :=
    List.Nodup.of_map Prod.fst (hinv.keys_nodup.sublist (List.Sublist.map _ List.filter_sublist))
  have hmap_nodup : (sub.map fun p => p.1.1).Nodup := by
    refine List.Nodup.map_on ?_ hsub_nodup
    intro p1 hp1 p2 hp2 hrow
    simp only [sub, List.mem_filter] at hp1 hp2
    have hc1 : p1.1.2 = e.2 := beq_iff_eq.mp hp1.2
    have hc2 : p2.1.2 = e.2 := beq_iff_eq.mp hp2.2
    exact list_map_fst_nodup_eq hinv.keys_nodup hp1.1 hp2.1 (Prod.ext hrow (hc1.trans hc2.symm))
  have hlen_eq : sub.length = rows.card := by
    dsimp [rows]
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have hrows_sub : insert e.1 rows ⊆ Finset.univ.filter (fun i => H i e.2 ≠ 0) := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hir
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    · simp only [rows, List.mem_toFinset, List.mem_map, sub, List.mem_filter] at hir
      rcases hir with ⟨p, ⟨hpacc, hpe⟩, rfl⟩
      have hcp : p.1.2 = e.2 := beq_iff_eq.mp hpe
      have hnz := hinv.edges_nz p hpacc
      rw [hcp] at hnz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
  have he1_nin : e.1 ∉ rows := by
    intro hmem
    simp only [rows, List.mem_toFinset, List.mem_map, sub, List.mem_filter] at hmem
    rcases hmem with ⟨p, ⟨hpacc, hpe⟩, hpr⟩
    have hcp : p.1.2 = e.2 := beq_iff_eq.mp hpe
    have hpeq : p.1 = e := Prod.ext hpr hcp
    exact hnin (hpeq ▸ List.mem_map_of_mem (f := Prod.fst) hpacc)
  have hwt : rows.card + 1 ≤ c := by
    calc
      rows.card + 1 = (insert e.1 rows).card := (Finset.card_insert_of_notMem he1_nin).symm
      _ ≤ colWeight H e.2 := Finset.card_le_card hrows_sub
      _ ≤ c := hc e.2
  change ((sub.map Prod.snd).toFinset).card ≤ c - 1
  omega

private lemma greedyStep_preserves {m n r c : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hr : ∀ i, rowWeight H i ≤ r) (hc : ∀ j, colWeight H j ≤ c)
    (acc : List ((Fin m × Fin n) × Fin (r + c - 1)))
    (hinv : GreedyInv H acc) (e : Fin m × Fin n) (hnin : e ∉ acc.map Prod.fst)
    (he : H e.1 e.2 ≠ 0) :
    GreedyInv H (greedyEdgeStep acc e) ∧
      (e ∈ (greedyEdgeStep acc e).map Prod.fst) ∧
      ∀ k ∈ acc.map Prod.fst, k ∈ (greedyEdgeStep acc e).map Prod.fst := by
  classical
  have hr_pos : 1 ≤ r := by
    have h1 : 1 ≤ rowWeight H e.1 := Finset.card_pos.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have := hr e.1; omega
  have hc_pos : 1 ≤ c := by
    have h1 : 1 ≤ colWeight H e.2 := Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have := hc e.2; omega
  let Srow : Finset (Fin (r + c - 1)) :=
    ((acc.filter fun p => p.1.1 == e.1).map Prod.snd).toFinset
  let Scol : Finset (Fin (r + c - 1)) :=
    ((acc.filter fun p => p.1.2 == e.2).map Prod.snd).toFinset
  have hcard_union : (Srow ∪ Scol).card < r + c - 1 := by
    have h1 : Srow.card ≤ r - 1 := row_used_colors_le H hr acc hinv e hnin he
    have h2 : Scol.card ≤ c - 1 := col_used_colors_le H hc acc hinv e hnin he
    have h3 : (Srow ∪ Scol).card ≤ Srow.card + Scol.card := Finset.card_union_le _ _
    omega
  have hex_k : ∃ k : Fin (r + c - 1), k ∉ Srow ∪ Scol := by
    have hlt : (Srow ∪ Scol).card < (Finset.univ : Finset (Fin (r + c - 1))).card := by
      simpa using hcard_union
    obtain ⟨k, _, hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, hkn⟩
  let pred := fun k : Fin (r + c - 1) =>
    !(acc.any fun p => p.2 == k && (p.1.1 == e.1 || p.1.2 == e.2))
  have hex_pred : ∃ k ∈ List.finRange (r + c - 1), pred k = true := by
    obtain ⟨k, hkn⟩ := hex_k
    refine ⟨k, List.mem_finRange k, ?_⟩
    simp only [pred, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
    intro p hp
    by_contra hbad
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hbad
    apply hkn
    rcases hbad with ⟨hpk, h1 | h2⟩
    · apply Finset.mem_union_left
      simp only [Srow, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨p, ⟨hp, beq_iff_eq.mpr h1⟩, hpk⟩
    · apply Finset.mem_union_right
      simp only [Scol, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨p, ⟨hp, beq_iff_eq.mpr h2⟩, hpk⟩
  have hfind : ∃ k, (List.finRange (r + c - 1)).find? pred = some k ∧ pred k = true := by
    cases hf : (List.finRange (r + c - 1)).find? pred with
    | none =>
      exfalso
      rcases hex_pred with ⟨k, hmk, hpk⟩
      exact absurd (List.find?_eq_none.mp hf k hmk) (by simp [hpk])
    | some k =>
      exact ⟨k, rfl, List.find?_some hf⟩
  rcases hfind with ⟨k, hfk, hpk⟩
  have hno : ∀ p ∈ acc, ¬(p.2 = k ∧ (p.1.1 = e.1 ∨ p.1.2 = e.2)) := by
    dsimp only [pred] at hpk
    simp only [Bool.not_eq_true', List.any_eq_false] at hpk
    intro p hp hbad
    have hfp := hpk p hp
    simp only [Bool.not_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hfp
    exact hfp hbad
  have hstep_eq : greedyEdgeStep acc e = (e, k) :: acc := by
    simp only [greedyEdgeStep, pred] at hfk ⊢
    rw [hfk]
  rw [hstep_eq]
  refine ⟨?_, by simp, fun x hx => by simp [hx]⟩
  refine
    { edges_nz := fun p hp => by
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact he
        · exact hinv.edges_nz p hp'
      keys_nodup := List.nodup_cons.mpr ⟨hnin, hinv.keys_nodup⟩
      disjoint_row_col := fun p1 hp1 p2 hp2 hne hk_eq => by
        rw [List.mem_cons] at hp1 hp2
        rcases hp1 with rfl | hp1' <;> rcases hp2 with rfl | hp2'
        · exact absurd rfl hne
        · have hp2no := hno p2 hp2'
          refine ⟨fun hr => hp2no ⟨hk_eq.symm, Or.inl hr.symm⟩,
                  fun hc => hp2no ⟨hk_eq.symm, Or.inr hc.symm⟩⟩
        · have hp1no := hno p1 hp1'
          refine ⟨fun hr => hp1no ⟨hk_eq, Or.inl hr⟩,
                  fun hc => hp1no ⟨hk_eq, Or.inr hc⟩⟩
        · exact hinv.disjoint_row_col p1 hp1' p2 hp2' hne hk_eq }

private lemma greedyEdgeColorTable_spec {m n r c : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hr : ∀ i, rowWeight H i ≤ r) (hc : ∀ j, colWeight H j ≤ c) :
    let T := greedyEdgeColorTable H (r + c - 1)
    GreedyInv H T ∧ ∀ e : Fin m × Fin n, H e.1 e.2 ≠ 0 → e ∈ T.map Prod.fst := by
  intro T
  suffices hgen : ∀ (l : List (Fin m × Fin n)) (acc : List ((Fin m × Fin n) × Fin (r + c - 1))),
      l.Nodup → (∀ e ∈ l, H e.1 e.2 ≠ 0) → (∀ e ∈ l, e ∉ acc.map Prod.fst) →
      GreedyInv H acc →
      GreedyInv H (l.foldl greedyEdgeStep acc) ∧
        (∀ e ∈ l, e ∈ (l.foldl greedyEdgeStep acc).map Prod.fst) ∧
        (∀ e ∈ acc.map Prod.fst, e ∈ (l.foldl greedyEdgeStep acc).map Prod.fst) by
    have hres := hgen (matEdges H) [] (nodup_matEdges H)
      (fun e he => (mem_matEdges H e).mp he) (fun _ _ => by simp) (greedyInv_nil H)
    exact ⟨hres.1, fun e he => hres.2.1 e ((mem_matEdges H e).mpr he)⟩
  intro l
  induction l with
  | nil =>
    intro acc _ _ _ hinv
    exact ⟨hinv, fun _ h => by simp at h, fun _ h => h⟩
  | cons e es ih =>
    intro acc hnd hnz hnin hinv
    simp only [List.nodup_cons] at hnd
    have he_nin : e ∉ acc.map Prod.fst := hnin e (List.mem_cons_self)
    have he_nz : H e.1 e.2 ≠ 0 := hnz e (List.mem_cons_self)
    obtain ⟨hinv', he_in', hacc'⟩ := greedyStep_preserves H hr hc acc hinv e he_nin he_nz
    have hdisj : ∀ e' ∈ es, e' ∉ (greedyEdgeStep acc e).map Prod.fst := by
      intro e' he' hbad
      have hsub : ∀ p ∈ greedyEdgeStep acc e, p.1 = e ∨ p ∈ acc := by
        intro p hp
        unfold greedyEdgeStep at hp
        cases hf : (List.finRange (r + c - 1)).find?
            (fun k => !(acc.any fun q => q.2 == k && (q.1.1 == e.1 || q.1.2 == e.2))) with
        | none => rw [hf] at hp; exact Or.inr hp
        | some k =>
          rw [hf] at hp
          rcases List.mem_cons.mp hp with rfl | hpa
          · exact Or.inl rfl
          · exact Or.inr hpa
      simp only [List.mem_map] at hbad
      rcases hbad with ⟨p, hp, rfl⟩
      rcases hsub p hp with hpe | hpa
      · rw [hpe] at he'; exact hnd.1 he'
      · exact hnin p.1 (List.mem_cons_of_mem e he') (List.mem_map_of_mem hpa)
    obtain ⟨hinvF, hesF, hprevF⟩ := ih (greedyEdgeStep acc e) hnd.2
      (fun x hx => hnz x (List.mem_cons_of_mem e hx)) hdisj hinv'
    refine ⟨hinvF, fun x hx => ?_, fun x hx => hprevF x (hacc' x hx)⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hprevF x he_in'
    · exact hesF x hx'

private def pDataQ {n mx mz : ℕ} (j : Fin n) : Fin (n + mx + mz) :=
  ⟨j.val, by omega⟩

private def pXQ {n mx mz : ℕ} (i : Fin mx) : Fin (n + mx + mz) :=
  ⟨n + i.val, by omega⟩

private def pZQ {n mx mz : ℕ} (i : Fin mz) : Fin (n + mx + mz) :=
  ⟨n + mx + i.val, by omega⟩

private lemma pDataQ_inj {n mx mz : ℕ} : Function.Injective (@pDataQ n mx mz) :=
  fun _ _ h => Fin.ext (by simpa [pDataQ] using congrArg Fin.val h)

private lemma pXQ_inj {n mx mz : ℕ} : Function.Injective (@pXQ n mx mz) := fun _ _ h => by
  ext; have := congrArg Fin.val h; simp [pXQ] at this; omega

private lemma pZQ_inj {n mx mz : ℕ} : Function.Injective (@pZQ n mx mz) := fun _ _ h => by
  ext; have := congrArg Fin.val h; simp [pZQ] at this; omega

private lemma pFlatMap_singleton_eq_map {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma pMem_map_finRange_three {n mx mz : ℕ} (q : Fin (n + mx + mz)) :
    q ∈ (List.finRange n).map pDataQ ++ (List.finRange mx).map pXQ ++
        (List.finRange mz).map pZQ := by
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  by_cases h1 : q.val < n
  · left; left; exact ⟨⟨q.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : q.val < n + mx
    · left; right; exact ⟨⟨q.val - n, by omega⟩, Fin.ext (by simp [pXQ]; omega)⟩
    · right; exact ⟨⟨q.val - n - mx, by omega⟩, Fin.ext (by simp [pZQ]; omega)⟩

private lemma pNodup_finRange_three {n mx mz : ℕ} :
    ((List.finRange n).map (@pDataQ n mx mz) ++ (List.finRange mx).map pXQ ++
      (List.finRange mz).map pZQ).Nodup := by
  refine List.nodup_append.mpr ⟨?_, (List.nodup_finRange mz).map pZQ_inj, fun a ha b hb he => ?_⟩
  · refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map pDataQ_inj,
      (List.nodup_finRange mx).map pXQ_inj, fun a ha b hb he => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨j, rfl⟩; rcases hb with ⟨i, rfl⟩
    have hv := congrArg Fin.val he; simp [pDataQ, pXQ] at hv; omega
  · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rcases hb with ⟨k, rfl⟩
    · have hv := congrArg Fin.val he; simp [pDataQ, pZQ] at hv; omega
    · have hv := congrArg Fin.val he; simp [pXQ, pZQ] at hv; omega

private lemma pPerm_finRange_of_nodup {N : ℕ} {l : List (Fin N)}
    (hnd : l.Nodup) (hmem : ∀ x : Fin N, x ∈ l) :
    l.Perm (List.finRange N) :=
  (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange N)).mpr
    fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem x⟩

/-- Parallel CNOT layer for color `k` on X checks. -/
def parallelXLayer {n mx mz K : ℕ} (C : CSSCode n mx mz) (k : Fin K) :
    List (OpH (n + mx + mz)) :=
  ((greedyEdgeColorTable C.hx K).filter fun p => p.2 == k).map
    fun p => .cx (pXQ p.1.1) (pDataQ p.1.2)

/-- Parallel CNOT layer for color `k` on Z checks. -/
def parallelZLayer {n mx mz K : ℕ} (C : CSSCode n mx mz) (k : Fin K) :
    List (OpH (n + mx + mz)) :=
  ((greedyEdgeColorTable C.hz K).filter fun p => p.2 == k).map
    fun p => .cx (pDataQ p.1.2) (pZQ p.1.1)

/-- Constant-depth `(r + c - 1)`-edge-colored parallel syndrome-extraction circuit for any
`(r, c)`-LDPC CSS code `C`: depth `2 * (r + c - 1) + 4`, ancilla retirement keeping `peakLiveQubits ≤ n + max mx mz`. -/
def parallelCSSSyndromeCirc {n mx mz : ℕ} (C : CSSCode n mx mz) (r c : ℕ) :
    CircuitH (n + mx + mz) where
  ticks :=
    [(List.finRange n).map (fun j => .prepZ (pDataQ j)) ++
      (List.finRange mx).map (fun i => .prepX (pXQ i))] ++
    ((List.finRange (r + c - 1)).map (parallelXLayer C) ++
     [(List.finRange mx).map (fun i => .measX (pXQ i)),
      (List.finRange mz).map (fun i => .prepZ (pZQ i))] ++
     (List.finRange (r + c - 1)).map (parallelZLayer C) ++
     [(List.finRange mz).map (fun i => .measZ (pZQ i)) ++
      (List.finRange n).map (fun j => .measZ (pDataQ j))])

lemma parallelCSSSyndromeCirc_depth {n mx mz : ℕ} (C : CSSCode n mx mz) (r c : ℕ) :
    (parallelCSSSyndromeCirc C r c).ticks.length = 2 * (r + c - 1) + 4 := by
  simp [parallelCSSSyndromeCirc]
  omega

lemma parallelCSSSyndromeCirc_cxok {n mx mz : ℕ} (C : CSSCode n mx mz) (r c : ℕ) :
    CXOkH (parallelCSSSyndromeCirc C r c) := by
  intro op hop _ _ hce
  subst hce
  simp only [CircuitH.locs, List.mem_flatten, List.mem_map, Prod.exists] at hop
  rcases hop with ⟨blk, ⟨tk', k, hmem, rfl⟩, hop⟩
  simp only [List.mem_append] at hop
  rcases hop with hop | hop
  · have hzip := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzip
    have htk : tk' ∈ (parallelCSSSyndromeCirc C r c).ticks :=
      hzip.2.2 ▸ List.getElem_mem hzip.2.1
    simp only [parallelCSSSyndromeCirc, List.append_assoc, List.cons_append, List.nil_append] at htk
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at htk
    rcases htk with rfl | ⟨k1, rfl⟩ | rfl | rfl | ⟨k2, rfl⟩ | rfl
    · simp only [List.mem_append, List.mem_map] at hop
      rcases hop with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · simp only [parallelXLayer, List.mem_map] at hop
      rcases hop with ⟨p, _, hc⟩
      cases hc
      intro he; have hv := congrArg Fin.val he; simp [pXQ, pDataQ] at hv; omega
    · simp only [List.mem_map] at hop; rcases hop with ⟨_, _, h⟩; cases h
    · simp only [List.mem_map] at hop; rcases hop with ⟨_, _, h⟩; cases h
    · simp only [parallelZLayer, List.mem_map] at hop
      rcases hop with ⟨p, _, hc⟩
      cases hc
      intro he; have hv := congrArg Fin.val he; simp [pDataQ, pZQ] at hv; omega
    · simp only [List.mem_append, List.mem_map] at hop
      rcases hop with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · simp only [CircuitH.idles, List.mem_map] at hop
    rcases hop with ⟨_, _, h⟩; cases h

private lemma xLayer_touched_nodup {n mx mz r c : ℕ} (C : CSSCode n mx mz)
    (hldpc : C.IsLDPC r c) (k : Fin (r + c - 1)) :
    (CircuitH.touched (parallelXLayer C k)).Nodup := by
  have hinv := (greedyEdgeColorTable_spec C.hx hldpc.1 hldpc.2.1).1
  unfold CircuitH.touched parallelXLayer
  let sub := (greedyEdgeColorTable C.hx (r + c - 1)).filter fun p => p.2 == k
  have hsub_nd : sub.Nodup :=
    List.Nodup.of_map Prod.fst (hinv.keys_nodup.sublist (List.Sublist.map _ List.filter_sublist))
  have hsub_spec : ∀ p1 ∈ sub, ∀ p2 ∈ sub, p1 ≠ p2 → p1.1.1 ≠ p2.1.1 ∧ p1.1.2 ≠ p2.1.2 := by
    intro p1 hp1 p2 hp2 hne
    simp only [sub, List.mem_filter] at hp1 hp2
    have hkeq : p1.2 = p2.2 := (beq_iff_eq.mp hp1.2).trans (beq_iff_eq.mp hp2.2).symm
    have hfne : p1.1 ≠ p2.1 := fun hf => hne (Prod.ext hf hkeq)
    exact hinv.disjoint_row_col p1 hp1.1 p2 hp2.1 hfne hkeq
  clear hinv
  change (CircuitH.touched (sub.map fun p => OpH.cx (pXQ p.1.1) (pDataQ p.1.2))).Nodup
  suffices hgen : ∀ l : List ((Fin mx × Fin n) × Fin (r + c - 1)), l.Nodup →
      (∀ p1 ∈ l, ∀ p2 ∈ l, p1 ≠ p2 → p1.1.1 ≠ p2.1.1 ∧ p1.1.2 ≠ p2.1.2) →
      (l.flatMap (fun p => (OpH.cx (pXQ (n := n) (mz := mz) p.1.1)
        (pDataQ (mx := mx) (mz := mz) p.1.2)).qubits)).Nodup by
    simpa [CircuitH.touched, List.flatMap_map, Function.comp_def] using hgen sub hsub_nd hsub_spec
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hnd hspec
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, OpH.qubits, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ih hnd.2 (fun a ha b hb => hspec a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    · rintro (he | hmem)
      · have hv := congrArg Fin.val he; simp [pXQ, pDataQ] at hv; omega
      · simp only [List.mem_flatMap] at hmem
        rcases hmem with ⟨p', hp', hq⟩
        have hne := hspec p List.mem_cons_self p' (List.mem_cons_of_mem _ hp')
          (fun heq => hnd.1 (heq ▸ hp'))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with he1 | he2
        · exact hne.1 (pXQ_inj he1)
        · have hv := congrArg Fin.val he2; simp [pXQ, pDataQ] at hv; omega
    · simp only [List.mem_flatMap]
      rintro ⟨p', hp', hq⟩
      have hne := hspec p List.mem_cons_self p' (List.mem_cons_of_mem _ hp')
        (fun heq => hnd.1 (heq ▸ hp'))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with he1 | he2
      · have hv := congrArg Fin.val he1; simp [pXQ, pDataQ] at hv; omega
      · exact hne.2 (pDataQ_inj he2)

private lemma zLayer_touched_nodup {n mx mz r c : ℕ} (C : CSSCode n mx mz)
    (hldpc : C.IsLDPC r c) (k : Fin (r + c - 1)) :
    (CircuitH.touched (parallelZLayer C k)).Nodup := by
  have hinv := (greedyEdgeColorTable_spec C.hz hldpc.2.2.1 hldpc.2.2.2).1
  unfold CircuitH.touched parallelZLayer
  let sub := (greedyEdgeColorTable C.hz (r + c - 1)).filter fun p => p.2 == k
  have hsub_nd : sub.Nodup :=
    List.Nodup.of_map Prod.fst (hinv.keys_nodup.sublist (List.Sublist.map _ List.filter_sublist))
  have hsub_spec : ∀ p1 ∈ sub, ∀ p2 ∈ sub, p1 ≠ p2 → p1.1.1 ≠ p2.1.1 ∧ p1.1.2 ≠ p2.1.2 := by
    intro p1 hp1 p2 hp2 hne
    simp only [sub, List.mem_filter] at hp1 hp2
    have hkeq : p1.2 = p2.2 := (beq_iff_eq.mp hp1.2).trans (beq_iff_eq.mp hp2.2).symm
    have hfne : p1.1 ≠ p2.1 := fun hf => hne (Prod.ext hf hkeq)
    exact hinv.disjoint_row_col p1 hp1.1 p2 hp2.1 hfne hkeq
  clear hinv
  change (CircuitH.touched (sub.map fun p => OpH.cx (pDataQ p.1.2) (pZQ p.1.1))).Nodup
  suffices hgen : ∀ l : List ((Fin mz × Fin n) × Fin (r + c - 1)), l.Nodup →
      (∀ p1 ∈ l, ∀ p2 ∈ l, p1 ≠ p2 → p1.1.1 ≠ p2.1.1 ∧ p1.1.2 ≠ p2.1.2) →
      (l.flatMap (fun p => (OpH.cx (pDataQ (mx := mx) (mz := mz) p.1.2)
        (pZQ (n := n) (mx := mx) p.1.1)).qubits)).Nodup by
    simpa [CircuitH.touched, List.flatMap_map, Function.comp_def] using hgen sub hsub_nd hsub_spec
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hnd hspec
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, OpH.qubits, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ih hnd.2 (fun a ha b hb => hspec a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    · rintro (he | hmem)
      · have hv := congrArg Fin.val he; simp [pDataQ, pZQ] at hv; omega
      · simp only [List.mem_flatMap] at hmem
        rcases hmem with ⟨p', hp', hq⟩
        have hne := hspec p List.mem_cons_self p' (List.mem_cons_of_mem _ hp')
          (fun heq => hnd.1 (heq ▸ hp'))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with he1 | he2
        · exact hne.2 (pDataQ_inj he1)
        · have hv := congrArg Fin.val he2; simp [pDataQ, pZQ] at hv; omega
    · simp only [List.mem_flatMap]
      rintro ⟨p', hp', hq⟩
      have hne := hspec p List.mem_cons_self p' (List.mem_cons_of_mem _ hp')
        (fun heq => hnd.1 (heq ▸ hp'))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with he1 | he2
      · have hv := congrArg Fin.val he1; simp [pDataQ, pZQ] at hv; omega
      · exact hne.1 (pZQ_inj he2)

private lemma block6_get_x {α : Type*} (t0 mxTk pzTk tEnd : α) (xs zs : List α)
    {j : ℕ} (hj : j < xs.length)
    (hl : j + 1 < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length) :
    ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[j + 1] = xs[j] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hj]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left hj]

private lemma block6_get_mx {α : Type*} (t0 mxTk pzTk tEnd : α) (xs zs : List α)
    (hl : xs.length + 1 < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length) :
    ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[xs.length + 1] = mxTk := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hl]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private lemma block6_get_pz {α : Type*} (t0 mxTk pzTk tEnd : α) (xs zs : List α)
    (hl : xs.length + 2 < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length) :
    ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[xs.length + 2] = pzTk := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hl]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (Nat.le_succ _), show xs.length + 1 - xs.length = 1 by omega]
  rfl

private lemma block6_get_z {α : Type*} (t0 mxTk pzTk tEnd : α) (xs zs : List α)
    {j : ℕ} (hj : j < zs.length)
    (hl : xs.length + 3 + j < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length) :
    ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[xs.length + 3 + j] = zs[j] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hj]
  rw [show xs.length + 3 + j = (xs.length + 2 + j) + 1 by omega]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega), show xs.length + 2 + j - xs.length = (j + 1) + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left hj]

private lemma block6_get_end {α : Type*} (t0 mxTk pzTk tEnd : α) (xs zs : List α)
    (hl : xs.length + zs.length + 3 < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length) :
    ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[xs.length + zs.length + 3] = tEnd := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hl]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega),
    show xs.length + zs.length + 2 - xs.length = zs.length + 2 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

lemma parallelCSSSyndromeCirc_valid {n mx mz r c : ℕ} (C : CSSCode n mx mz)
    (hldpc : C.IsLDPC r c) :
    (parallelCSSSyndromeCirc C r c).Valid := by
  set K := r + c - 1
  set t0 := (List.finRange n).map (fun j => OpH.prepZ (pDataQ (mx := mx) (mz := mz) j)) ++
            (List.finRange mx).map (fun i => OpH.prepX (pXQ (n := n) (mz := mz) i))
  set mxTk := (List.finRange mx).map (fun i => OpH.measX (pXQ (n := n) (mz := mz) i))
  set pzTk := (List.finRange mz).map (fun i => OpH.prepZ (pZQ (n := n) (mx := mx) i))
  set tEnd := (List.finRange mz).map (fun i => OpH.measZ (pZQ (n := n) (mx := mx) i)) ++
              (List.finRange n).map (fun j => OpH.measZ (pDataQ (mx := mx) (mz := mz) j))
  have ht0_nd : (CircuitH.touched t0).Nodup := by
    have ht : CircuitH.touched t0 =
        (List.finRange n).map (pDataQ (mx := mx) (mz := mz)) ++
        (List.finRange mx).map (pXQ (n := n) (mz := mz)) := by
      simp [t0, CircuitH.touched, List.flatMap_append, List.flatMap_map, OpH.qubits,
        pFlatMap_singleton_eq_map]
    rw [ht]
    refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map pDataQ_inj,
      (List.nodup_finRange mx).map pXQ_inj, fun a ha b hb he => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨j, rfl⟩; rcases hb with ⟨i, rfl⟩
    have hv := congrArg Fin.val he; simp [pDataQ, pXQ] at hv; omega
  have htEnd_nd : (CircuitH.touched tEnd).Nodup := by
    have ht : CircuitH.touched tEnd =
        (List.finRange mz).map (pZQ (n := n) (mx := mx)) ++
        (List.finRange n).map (pDataQ (mx := mx) (mz := mz)) := by
      simp [tEnd, CircuitH.touched, List.flatMap_append, List.flatMap_map, OpH.qubits,
        pFlatMap_singleton_eq_map]
    rw [ht]
    refine List.nodup_append.mpr ⟨(List.nodup_finRange mz).map pZQ_inj,
      (List.nodup_finRange n).map pDataQ_inj, fun a ha b hb he => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩
    have hv := congrArg Fin.val he; simp [pZQ, pDataQ] at hv; omega
  have hticks_eq : (parallelCSSSyndromeCirc C r c).ticks =
      [t0] ++ (List.finRange K).map (parallelXLayer C) ++ [mxTk, pzTk] ++
        (List.finRange K).map (parallelZLayer C) ++ [tEnd] := by
    simp [parallelCSSSyndromeCirc, t0, mxTk, pzTk, tEnd, K, List.append_assoc]
  have hft : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l :=
    fun l => List.filter_eq_self.mpr (fun _ _ => rfl)
  have hff : ∀ {α : Type} (l : List α), l.filter (fun _ => false) = [] :=
    fun l => List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tk htk
    rw [hticks_eq] at htk
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
      List.not_mem_nil, or_false, true_and] at htk
    rcases htk with (((rfl | ⟨k, rfl⟩) | (rfl | rfl)) | ⟨k, rfl⟩) | rfl
    · exact ht0_nd
    · exact xLayer_touched_nodup C hldpc k
    · have : CircuitH.touched mxTk = (List.finRange mx).map (pXQ (n := n) (mz := mz)) := by
        simp [mxTk, CircuitH.touched, List.flatMap_map, OpH.qubits, pFlatMap_singleton_eq_map]
      rw [this]; exact (List.nodup_finRange mx).map pXQ_inj
    · have : CircuitH.touched pzTk = (List.finRange mz).map (pZQ (n := n) (mx := mx)) := by
        simp [pzTk, CircuitH.touched, List.flatMap_map, OpH.qubits, pFlatMap_singleton_eq_map]
      rw [this]; exact (List.nodup_finRange mz).map pZQ_inj
    · exact zLayer_touched_nodup C hldpc k
    · exact htEnd_nd
  · have hx_flat : (((List.finRange K).map (parallelXLayer C)).flatten.filter OpH.isPrep) = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop hp
      rw [List.mem_flatten] at hop
      rcases hop with ⟨l, hl, hopl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨k, _, rfl⟩
      simp only [parallelXLayer, List.mem_map] at hopl
      rcases hopl with ⟨_, _, rfl⟩
      cases hp
    have hz_flat : (((List.finRange K).map (parallelZLayer C)).flatten.filter OpH.isPrep) = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop hp
      rw [List.mem_flatten] at hop
      rcases hop with ⟨l, hl, hopl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨k, _, rfl⟩
      simp only [parallelZLayer, List.mem_map] at hopl
      rcases hopl with ⟨_, _, rfl⟩
      cases hp
    have hpreps : (((parallelCSSSyndromeCirc C r c).ticks.flatten.filter OpH.isPrep).flatMap OpH.qubits) =
        (List.finRange n).map (pDataQ (mx := mx) (mz := mz)) ++
        (List.finRange mx).map (pXQ (n := n) (mz := mz)) ++
        (List.finRange mz).map (pZQ (n := n) (mx := mx)) := by
      rw [hticks_eq]
      simp only [List.flatten_append, List.filter_append, List.flatMap_append,
        List.flatten_singleton, hx_flat, hz_flat]
      simp [t0, mxTk, pzTk, tEnd, List.filter_append, List.filter_map, Function.comp_def,
        OpH.isPrep, hft, hff, List.flatMap_map, OpH.qubits, pFlatMap_singleton_eq_map,
        List.append_assoc]
    rw [hpreps]
    exact pPerm_finRange_of_nodup pNodup_finRange_three pMem_map_finRange_three
  · have hx_flat : (((List.finRange K).map (parallelXLayer C)).flatten.filter OpH.isMeas) = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop hp
      rw [List.mem_flatten] at hop
      rcases hop with ⟨l, hl, hopl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨k, _, rfl⟩
      simp only [parallelXLayer, List.mem_map] at hopl
      rcases hopl with ⟨_, _, rfl⟩
      cases hp
    have hz_flat : (((List.finRange K).map (parallelZLayer C)).flatten.filter OpH.isMeas) = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop hp
      rw [List.mem_flatten] at hop
      rcases hop with ⟨l, hl, hopl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨k, _, rfl⟩
      simp only [parallelZLayer, List.mem_map] at hopl
      rcases hopl with ⟨_, _, rfl⟩
      cases hp
    have hmeas : (((parallelCSSSyndromeCirc C r c).ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits) =
        ((List.finRange mx).map (pXQ (n := n) (mz := mz)) ++
         (List.finRange mz).map (pZQ (n := n) (mx := mx))) ++
        (List.finRange n).map (pDataQ (mx := mx) (mz := mz)) := by
      rw [hticks_eq]
      simp only [List.flatten_append, List.filter_append, List.flatMap_append,
        List.flatten_singleton, hx_flat, hz_flat]
      simp [t0, mxTk, pzTk, tEnd, List.filter_append, List.filter_map, Function.comp_def,
        OpH.isMeas, hft, hff, List.flatMap_map, OpH.qubits, pFlatMap_singleton_eq_map,
        List.append_assoc]
    rw [hmeas]
    refine List.Perm.trans List.perm_append_comm ?_
    simpa [List.append_assoc] using pPerm_finRange_of_nodup pNodup_finRange_three pMem_map_finRange_three
  · intro ⟨tk, k⟩ hmem op hop q hqop
    let xs := (List.finRange K).map (parallelXLayer C)
    let zs := (List.finRange K).map (parallelZLayer C)
    have hxs_len : xs.length = K := by simp [xs]
    have hzs_len : zs.length = K := by simp [zs]
    rw [hticks_eq] at hmem
    have hzip := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzip
    have hpre_data : ∀ k0, 1 ≤ k0 → ∀ j : Fin n,
        pDataQ (mx := mx) (mz := mz) j ∈ (parallelCSSSyndromeCirc C r c).preppedBefore k0 := by
      intro k0 hk0 j
      simp only [CircuitH.preppedBefore, hticks_eq, List.cons_append, List.nil_append]
      rcases k0 with _ | k'
      · omega
      · simp only [List.take_succ_cons, List.flatten_cons, List.filter_append, List.flatMap_append,
          List.mem_append]
        left
        simp only [t0, List.filter_append, List.flatMap_append, List.mem_append, List.mem_flatMap,
          List.mem_filter, List.mem_map, List.mem_finRange, true_and]
        left; exact ⟨.prepZ (pDataQ j), ⟨⟨j, rfl⟩, rfl⟩, by simp [OpH.qubits]⟩
    have hpre_X : ∀ k0, 1 ≤ k0 → ∀ i : Fin mx,
        pXQ (n := n) (mz := mz) i ∈ (parallelCSSSyndromeCirc C r c).preppedBefore k0 := by
      intro k0 hk0 i
      simp only [CircuitH.preppedBefore, hticks_eq, List.cons_append, List.nil_append]
      rcases k0 with _ | k'
      · omega
      · simp only [List.take_succ_cons, List.flatten_cons, List.filter_append, List.flatMap_append,
          List.mem_append]
        left
        simp only [t0, List.filter_append, List.flatMap_append, List.mem_append, List.mem_flatMap,
          List.mem_filter, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨.prepX (pXQ i), ⟨⟨i, rfl⟩, rfl⟩, by simp [OpH.qubits]⟩
    have hpre_Z : ∀ k0, K + 3 ≤ k0 → ∀ i : Fin mz,
        pZQ (n := n) (mx := mx) i ∈ (parallelCSSSyndromeCirc C r c).preppedBefore k0 := by
      intro k0 hk0 i
      simp only [CircuitH.preppedBefore, hticks_eq]
      have hidx : K + 2 < (([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).take k0).length := by
        rw [List.length_take]; simp [xs, zs]; omega
      have hget : (([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).take k0)[K + 2] = pzTk := by
        rw [List.getElem_take]
        have hm := block6_get_pz t0 mxTk pzTk tEnd xs zs (by simp [hxs_len, hzs_len])
        simpa [hxs_len] using hm
      have hpz_mem := List.getElem_mem hidx
      rw [hget] at hpz_mem
      simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten]
      exact ⟨.prepZ (pZQ i), ⟨⟨pzTk, hpz_mem, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩, rfl⟩,
        by simp [OpH.qubits]⟩
    have hmeas_before : ∀ k0, ∀ q0 ∈ (parallelCSSSyndromeCirc C r c).measuredBefore k0,
        (q0.val < n ∧ 2 * K + 4 ≤ k0) ∨
        (n ≤ q0.val ∧ q0.val < n + mx ∧ K + 2 ≤ k0) ∨
        (n + mx ≤ q0.val ∧ 2 * K + 4 ≤ k0) := by
      intro k0 q0 hqm
      simp only [CircuitH.measuredBefore, hticks_eq, List.mem_flatMap, List.mem_filter,
        List.mem_flatten] at hqm
      rcases hqm with ⟨op', ⟨⟨tk', htk', hop'⟩, hm'⟩, hq'⟩
      have hk' := List.mem_iff_getElem.mp htk'
      rcases hk' with ⟨idx, hidx_lt, rfl⟩
      rw [List.length_take] at hidx_lt
      have hidx_k0 : idx < k0 := lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _)
      have hidx_len : idx < ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd]).length :=
        lt_of_lt_of_le hidx_lt (Nat.min_le_right _ _)
      rw [List.getElem_take] at hop'
      rcases idx with _ | idx1
      · simp [List.cons_append, t0] at hop'
        rcases hop' with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩ <;> cases hm'
      · by_cases h1 : idx1 < K
        · have heq : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[idx1 + 1] =
              parallelXLayer C ⟨idx1, h1⟩ := by
            have hm := block6_get_x t0 mxTk pzTk tEnd xs zs (by rw [hxs_len]; exact h1) hidx_len
            simpa [xs] using hm
          rw [heq] at hop'
          simp [parallelXLayer] at hop'
          rcases hop' with ⟨_, _, _, rfl⟩; cases hm'
        · by_cases h2 : idx1 = K
          · subst h2
            have heq : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[K + 1] = mxTk := by
              have hm := block6_get_mx t0 mxTk pzTk tEnd xs zs (by rwa [hxs_len])
              simpa [hxs_len] using hm
            rw [heq] at hop'
            simp only [mxTk, List.mem_map, List.mem_finRange, true_and] at hop'
            rcases hop' with ⟨i, rfl⟩
            simp only [OpH.qubits, List.mem_singleton] at hq'; subst hq'
            right; left; refine ⟨by simp [pXQ], by simp [pXQ], by omega⟩
          · by_cases h3 : idx1 = K + 1
            · subst h3
              have heq : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[K + 1 + 1] = pzTk := by
                have hm := block6_get_pz t0 mxTk pzTk tEnd xs zs (by rwa [hxs_len])
                simpa [hxs_len] using hm
              rw [heq] at hop'
              simp only [pzTk, List.mem_map, List.mem_finRange, true_and] at hop'
              rcases hop' with ⟨i, rfl⟩; cases hm'
            · by_cases h4 : idx1 < 2 * K + 2
              · have hd_lt : idx1 - (K + 2) < K := by dsimp [K] at h4; omega
                have hidx_eq : xs.length + 3 + (idx1 - (K + 2)) = idx1 + 1 := by
                  rw [hxs_len]; dsimp [K] at h1 h2 h3; omega
                have heq : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[idx1 + 1] =
                    parallelZLayer C ⟨idx1 - (K + 2), hd_lt⟩ := by
                  have hm := block6_get_z t0 mxTk pzTk tEnd xs zs (by rw [hzs_len]; exact hd_lt)
                    (by rw [hidx_eq]; exact hidx_len)
                  have hm' : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[idx1 + 1] = zs[idx1 - (K + 2)] := by
                    simpa [hidx_eq] using hm
                  simpa [zs] using hm'
                rw [heq] at hop'
                simp [parallelZLayer] at hop'
                rcases hop' with ⟨_, _, _, rfl⟩; cases hm'
              · simp only [List.length_append, List.length_cons, List.length_nil, hxs_len, hzs_len] at hidx_len
                omega
    rcases k with _ | k1
    · have htk0 : tk = t0 := by
        simpa using hzip.2.2
      rw [htk0] at hop
      simp only [t0, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hop
      rcases hop with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;>
        exact ⟨fun h => by simp [OpH.isPrep] at h, fun h => by simp [CircuitH.measuredBefore] at h⟩
    · by_cases hk1 : k1 < K
      · have htkx : tk = parallelXLayer C ⟨k1, hk1⟩ := by
          have hm := block6_get_x t0 mxTk pzTk tEnd xs zs (by rw [hxs_len]; exact hk1) hzip.2.1
          exact hzip.2.2.trans (by simpa [xs] using hm)
        rw [htkx] at hop
        simp only [parallelXLayer, List.mem_map] at hop
        rcases hop with ⟨p, _, rfl⟩
        simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
        rcases hqop with rfl | rfl
        · refine ⟨fun _ => hpre_X (k1 + 1) (by omega) p.1.1, fun hm => ?_⟩
          rcases hmeas_before (k1 + 1) _ hm with ⟨h, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
          · have := p.1.1.isLt; simp [pXQ] at h
          · omega
          · omega
        · refine ⟨fun _ => hpre_data (k1 + 1) (by omega) p.1.2, fun hm => ?_⟩
          rcases hmeas_before (k1 + 1) _ hm with ⟨_, h2⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
          · omega
          · have := p.1.2.isLt; simp [pDataQ] at h; omega
          · have := p.1.2.isLt; simp [pDataQ] at h; omega
      · by_cases hk2 : k1 = K
        · subst hk2
          have htkmx : tk = mxTk := by
            have hm := block6_get_mx t0 mxTk pzTk tEnd xs zs (by rw [hxs_len]; exact hzip.2.1)
            exact hzip.2.2.trans (by simpa [hxs_len] using hm)
          rw [htkmx] at hop
          simp only [mxTk, List.mem_map, List.mem_finRange, true_and] at hop
          rcases hop with ⟨i, rfl⟩
          simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
          refine ⟨fun _ => hpre_X (K + 1) (by omega) i, fun hm => ?_⟩
          rcases hmeas_before (K + 1) _ hm with ⟨h, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
          · simp [pXQ] at h
          · omega
          · omega
        · by_cases hk3 : k1 = K + 1
          · subst hk3
            have htkpz : tk = pzTk := by
              have hm := block6_get_pz t0 mxTk pzTk tEnd xs zs (by rw [hxs_len]; exact hzip.2.1)
              exact hzip.2.2.trans (by simpa [hxs_len] using hm)
            rw [htkpz] at hop
            simp only [pzTk, List.mem_map, List.mem_finRange, true_and] at hop
            rcases hop with ⟨i, rfl⟩
            simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
            refine ⟨fun h => by simp [OpH.isPrep] at h, fun hm => ?_⟩
            rcases hmeas_before (K + 1 + 1) _ hm with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h2⟩
            · simp [pZQ] at h; omega
            · simp [pZQ] at h
            · omega
          · by_cases hk4 : k1 < 2 * K + 2
            · have hd_lt : k1 - (K + 2) < K := by dsimp [K] at hk4; omega
              have hk_eq : xs.length + 3 + (k1 - (K + 2)) = k1 + 1 := by
                rw [hxs_len]; dsimp [K] at hk1 hk2 hk3; omega
              have htkz : tk = parallelZLayer C ⟨k1 - (K + 2), hd_lt⟩ := by
                have hm := block6_get_z t0 mxTk pzTk tEnd xs zs (by rw [hzs_len]; exact hd_lt)
                  (by rw [hk_eq]; exact hzip.2.1)
                have hm' : ([t0] ++ xs ++ [mxTk, pzTk] ++ zs ++ [tEnd])[k1 + 1]'(by simpa [xs, zs] using hzip.2.1) =
                    zs[k1 - (K + 2)] := by
                  simpa [hk_eq] using hm
                exact hzip.2.2.trans (hm'.trans (by simp [zs]))
              rw [htkz] at hop
              simp only [parallelZLayer, List.mem_map] at hop
              rcases hop with ⟨p, _, rfl⟩
              simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
              rcases hqop with rfl | rfl
              · refine ⟨fun _ => hpre_data (k1 + 1) (by omega) p.1.2, fun hm => ?_⟩
                rcases hmeas_before (k1 + 1) _ hm with ⟨_, h2⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
                · omega
                · have := p.1.2.isLt; simp [pDataQ] at h; omega
                · have := p.1.2.isLt; simp [pDataQ] at h; omega
              · refine ⟨fun _ => hpre_Z (k1 + 1) (by omega) p.1.1, fun hm => ?_⟩
                rcases hmeas_before (k1 + 1) _ hm with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h2⟩
                · simp [pZQ] at h; omega
                · simp [pZQ] at h
                · omega
            · have hk5 : k1 = 2 * K + 2 := by
                have hl := hzip.2.1
                simp only [List.length_append, List.length_cons, List.length_nil,
                  List.length_map, List.length_finRange] at hl
                omega
              subst hk5
              have htkend : tk = tEnd := by
                have hk_eq : xs.length + zs.length + 3 = 2 * K + 2 + 1 := by
                  rw [hxs_len, hzs_len]; omega
                have hm := block6_get_end t0 mxTk pzTk tEnd xs zs (by rw [hk_eq]; exact hzip.2.1)
                exact hzip.2.2.trans (by simpa [hk_eq] using hm)
              rw [htkend] at hop
              simp only [tEnd, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hop
              rcases hop with ⟨i, rfl⟩ | ⟨j, rfl⟩
              · simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
                refine ⟨fun _ => hpre_Z (2 * K + 2 + 1) (by omega) i, fun hm => ?_⟩
                rcases hmeas_before (2 * K + 2 + 1) _ hm with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h2⟩
                · simp [pZQ] at h; omega
                · simp [pZQ] at h
                · omega
              · simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
                refine ⟨fun _ => hpre_data (2 * K + 2 + 1) (by omega) j, fun hm => ?_⟩
                rcases hmeas_before (2 * K + 2 + 1) _ hm with ⟨_, h2⟩ | ⟨h, _, _⟩ | ⟨h, _⟩
                · omega
                · have := j.isLt; simp [pDataQ] at h; omega
                · have := j.isLt; simp [pDataQ] at h; omega

lemma parallelCSSSyndromeCirc_peakLive_le {n mx mz r c : ℕ} (C : CSSCode n mx mz) :
    (parallelCSSSyndromeCirc C r c).peakLiveQubits ≤ n + max mx mz := by
  unfold CircuitH.peakLiveQubits
  suffices hstep : ∀ k ≤ (parallelCSSSyndromeCirc C r c).ticks.length,
      ((parallelCSSSyndromeCirc C r c).liveQubitsAt k).card ≤ n + max mx mz by
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ n + max mx mz →
        (∀ x ∈ l, ((parallelCSSSyndromeCirc C r c).liveQubitsAt x).card ≤ n + max mx mz) →
        l.foldl (fun m k => max m ((parallelCSSSyndromeCirc C r c).liveQubitsAt k).card) acc ≤ n + max mx mz := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hall
        exact ih _ (max_le hacc (hall x (by simp))) (fun y hy => hall y (by simp [hy]))
    exact hfold _ 0 (Nat.zero_le _) (fun k hk => hstep k (by simp at hk; omega))
  intro k hk
  set K := r + c - 1
  have hlen : (parallelCSSSyndromeCirc C r c).ticks.length = 2 * K + 4 :=
    parallelCSSSyndromeCirc_depth C r c
  rw [hlen] at hk
  let dataFin : Finset (Fin (n + mx + mz)) := Finset.univ.filter fun q => q.val < n
  let xFin : Finset (Fin (n + mx + mz)) := Finset.univ.filter fun q => n ≤ q.val ∧ q.val < n + mx
  let zFin : Finset (Fin (n + mx + mz)) := Finset.univ.filter fun q => n + mx ≤ q.val
  have hdata_card : dataFin.card ≤ n := by
    have : dataFin ⊆ Finset.univ.image (pDataQ (mx := mx) (mz := mz)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Finset.mem_image.mpr ⟨⟨q.val, hq.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact (Finset.card_le_card this).trans ((Finset.card_image_le).trans (by simp))
  have hx_card : xFin.card ≤ mx := by
    have : xFin ⊆ Finset.univ.image (pXQ (n := n) (mz := mz)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Finset.mem_image.mpr ⟨⟨q.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [pXQ]; omega)⟩
    exact (Finset.card_le_card this).trans ((Finset.card_image_le).trans (by simp))
  have hz_card : zFin.card ≤ mz := by
    have : zFin ⊆ Finset.univ.image (pZQ (n := n) (mx := mx)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Finset.mem_image.mpr ⟨⟨q.val - n - mx, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [pZQ]; omega)⟩
    exact (Finset.card_le_card this).trans ((Finset.card_image_le).trans (by simp))
  let t0p := (List.finRange n).map (fun j => OpH.prepZ (pDataQ (mx := mx) (mz := mz) j)) ++
      (List.finRange mx).map (fun i => OpH.prepX (pXQ (n := n) (mz := mz) i))
  let mxTkp := (List.finRange mx).map (fun i => OpH.measX (pXQ (n := n) (mz := mz) i))
  let pzTkp := (List.finRange mz).map (fun i => OpH.prepZ (pZQ (n := n) (mx := mx) i))
  let tEndp := (List.finRange mz).map (fun i => OpH.measZ (pZQ (n := n) (mx := mx) i)) ++
      (List.finRange n).map (fun j => OpH.measZ (pDataQ (mx := mx) (mz := mz) j))
  let xsp := (List.finRange K).map (parallelXLayer C)
  let zsp := (List.finRange K).map (parallelZLayer C)
  have hxsp_len : xsp.length = K := by simp [xsp]
  have hzsp_len : zsp.length = K := by simp [zsp]
  have htp_eq : (parallelCSSSyndromeCirc C r c).ticks =
      [t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp] := by
    simp [parallelCSSSyndromeCirc, t0p, mxTkp, pzTkp, tEndp, xsp, zsp, K, List.append_assoc]
  have htick_mx : (parallelCSSSyndromeCirc C r c).ticks[K + 1]'(by rw [hlen]; omega) =
      (List.finRange mx).map (fun i => OpH.measX (pXQ i)) := by
    have hl : xsp.length + 1 < ([t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp]).length := by
      simp [hxsp_len, hzsp_len]
    have hm := block6_get_mx t0p mxTkp pzTkp tEndp xsp zsp hl
    have hm' : ([t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp])[K + 1]'(by simpa [hxsp_len] using hl) =
        mxTkp := by
      simpa [hxsp_len] using hm
    simpa [htp_eq, mxTkp] using hm'
  have htick_end : (parallelCSSSyndromeCirc C r c).ticks[2 * K + 3]'(by rw [hlen]; omega) =
      (List.finRange mz).map (fun i => OpH.measZ (pZQ i)) ++
      (List.finRange n).map (fun j => OpH.measZ (pDataQ j)) := by
    have hsum_len : xsp.length + zsp.length + 3 = 2 * K + 3 := by
      rw [hxsp_len, hzsp_len]; omega
    have hl : xsp.length + zsp.length + 3 <
        ([t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp]).length := by
      simp [hxsp_len, hzsp_len]; omega
    have hm := block6_get_end t0p mxTkp pzTkp tEndp xsp zsp hl
    have hm' : ([t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp])[2 * K + 3]'(by simpa [hsum_len] using hl) =
        tEndp := by
      simpa [hsum_len] using hm
    simpa [htp_eq, tEndp] using hm'
  rcases k with _ | k'
  · have h0 : (parallelCSSSyndromeCirc C r c).liveQubitsAt 0 = ∅ := by
      ext q; simp [CircuitH.liveQubitsAt, CircuitH.preppedBefore]
    rw [h0, Finset.card_empty]; omega
  · by_cases hk1 : k' + 1 ≤ K + 2
    · have hsub : (parallelCSSSyndromeCirc C r c).liveQubitsAt (k' + 1) ⊆ dataFin ∪ xFin := by
        intro q hq
        rw [CircuitH.liveQubitsAt, Finset.mem_filter] at hq
        have hqp := hq.2.1
        simp only [CircuitH.preppedBefore, List.mem_flatMap, List.mem_filter, List.mem_flatten] at hqp
        rcases hqp with ⟨op, ⟨⟨tk, htk, hop⟩, hprep⟩, hqop⟩
        have hk_idx := List.mem_iff_getElem.mp htk
        rcases hk_idx with ⟨idx, hidx_lt, rfl⟩
        rw [List.length_take] at hidx_lt
        have hidx_k : idx < k' + 1 := lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _)
        rw [List.getElem_take] at hop
        have hidx_ticks : idx < (parallelCSSSyndromeCirc C r c).ticks.length := by rw [hlen]; omega
        rcases idx with _ | idx1
        · have heq : (parallelCSSSyndromeCirc C r c).ticks[0] =
              (List.finRange n).map (fun j => OpH.prepZ (pDataQ j)) ++
              (List.finRange mx).map (fun i => OpH.prepX (pXQ i)) := rfl
          rw [heq] at hop
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hop
          rcases hop with ⟨j, rfl⟩ | ⟨i, rfl⟩
          · simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pDataQ]⟩)
          · simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pXQ]⟩)
        · have hidx1_lt : idx1 < K + 1 := by omega
          by_cases h1 : idx1 < K
          · have heq : (parallelCSSSyndromeCirc C r c).ticks[idx1 + 1] = parallelXLayer C ⟨idx1, h1⟩ := by
              have hl : idx1 + 1 < ([t0p] ++ xsp ++ [mxTkp, pzTkp] ++ zsp ++ [tEndp]).length := by
                rw [← htp_eq]; exact hidx_ticks
              have hm := block6_get_x t0p mxTkp pzTkp tEndp xsp zsp (by rw [hxsp_len]; exact h1) hl
              simpa [htp_eq, xsp] using hm
            rw [heq] at hop
            simp [parallelXLayer] at hop
            rcases hop with ⟨_, _, _, rfl⟩; cases hprep
          · have h2 : idx1 = K := by omega
            subst h2
            rw [htick_mx] at hop
            simp at hop; rcases hop with ⟨_, rfl⟩; cases hprep
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    · by_cases hk2 : k' + 1 < 2 * K + 4
      · have hsub : (parallelCSSSyndromeCirc C r c).liveQubitsAt (k' + 1) ⊆ dataFin ∪ zFin := by
          intro q hq
          rw [CircuitH.liveQubitsAt, Finset.mem_filter] at hq
          by_cases h1 : q.val < n
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · by_cases h2 : q.val < n + mx
            · exfalso
              apply hq.2.2
              simp only [CircuitH.measuredBefore, List.mem_flatMap, List.mem_filter, List.mem_flatten]
              have hidx : K + 1 < ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1)).length := by
                rw [List.length_take, hlen]; omega
              have hget : ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1))[K + 1] =
                  (List.finRange mx).map (fun i => OpH.measX (pXQ i)) := by
                rw [List.getElem_take]; exact htick_mx
              refine ⟨.measX q, ⟨⟨_, hget ▸ List.getElem_mem hidx, ?_⟩, rfl⟩, by simp [OpH.qubits]⟩
              simp only [List.mem_map, List.mem_finRange, true_and]
              exact ⟨⟨q.val - n, by omega⟩, by congr 1; exact Fin.ext (by simp [pXQ]; omega)⟩
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      · have hfull : k' + 1 = 2 * K + 4 := by omega
        have hsub : (parallelCSSSyndromeCirc C r c).liveQubitsAt (k' + 1) = ∅ := by
          ext q
          simp only [CircuitH.liveQubitsAt, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and, not_not]
          intro _
          simp only [CircuitH.measuredBefore, List.mem_flatMap, List.mem_filter, List.mem_flatten]
          by_cases h1 : q.val < n
          · have hidx : 2 * K + 3 < ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1)).length := by
              rw [List.length_take, hlen]; omega
            have hget : ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1))[2 * K + 3] =
                (List.finRange mz).map (fun i => OpH.measZ (pZQ i)) ++
                (List.finRange n).map (fun j => OpH.measZ (pDataQ j)) := by
              rw [List.getElem_take]; exact htick_end
            refine ⟨.measZ q, ⟨⟨_, hget ▸ List.getElem_mem hidx, ?_⟩, rfl⟩, by simp [OpH.qubits]⟩
            rw [List.mem_append]; right
            simp only [List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨q.val, h1⟩, rfl⟩
          · by_cases h2 : q.val < n + mx
            · have hidx : K + 1 < ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1)).length := by
                rw [List.length_take, hlen]; omega
              have hget : ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1))[K + 1] =
                  (List.finRange mx).map (fun i => OpH.measX (pXQ i)) := by
                rw [List.getElem_take]; exact htick_mx
              refine ⟨.measX q, ⟨⟨_, hget ▸ List.getElem_mem hidx, ?_⟩, rfl⟩, by simp [OpH.qubits]⟩
              simp only [List.mem_map, List.mem_finRange, true_and]
              exact ⟨⟨q.val - n, by omega⟩, by congr 1; exact Fin.ext (by simp [pXQ]; omega)⟩
            · have hidx : 2 * K + 3 < ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1)).length := by
                rw [List.length_take, hlen]; omega
              have hget : ((parallelCSSSyndromeCirc C r c).ticks.take (k' + 1))[2 * K + 3] =
                  (List.finRange mz).map (fun i => OpH.measZ (pZQ i)) ++
                  (List.finRange n).map (fun j => OpH.measZ (pDataQ j)) := by
                rw [List.getElem_take]; exact htick_end
              refine ⟨.measZ q, ⟨⟨_, hget ▸ List.getElem_mem hidx, ?_⟩, rfl⟩, by simp [OpH.qubits]⟩
              rw [List.mem_append]; left
              simp only [List.mem_map, List.mem_finRange, true_and]
              exact ⟨⟨q.val - n - mx, by omega⟩, by congr 1; exact Fin.ext (by simp [pZQ]; omega)⟩
        rw [hsub, Finset.card_empty]; omega

/-- Constant-degree fault graph construction from bounded-size neighbor lists. -/
noncomputable def FaultGraph.ofAdjList {V : Type*} (adj : V → V → Prop)
    (hsymm : ∀ {u w}, adj u w → adj w u) (Δ : ℕ) (_hΔ : 1 ≤ Δ)
    (nbrs : V → List V) (hlen : ∀ v, (nbrs v).length ≤ Δ)
    (hspec : ∀ u w, adj u w → w ∈ nbrs u) : FaultGraph V Δ where
  adj := adj
  symm := hsymm
  step := fun v i => if h : i.val < (nbrs v).length then (nbrs v)[i.val] else v
  step_spec := by
    intro u w hadj
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp (hspec u w hadj)
    have hlt : idx < Δ := lt_of_lt_of_le hidx_lt (hlen u)
    refine ⟨⟨idx, hlt⟩, ?_⟩
    simp [hidx_lt, hget]

/-- Helper turning any `LinearFaultSystem` over `parallelCSSSyndromeCirc` with constant
detector degree `Δ` independent of block length into its asymptotic threshold TV bound. -/
theorem parallelCSS_cluster_tv_bound {n mx mz r c mS mO Δ d : ℕ}
    (C : CSSCode n mx mz) (_hC : C.IsLDPC r c)
    (hord : prepTOrderOK (parallelCSSSyndromeCirc C r c).locs = true)
    (sys : LinearFaultSystem (LocH (parallelCSSSyndromeCirc C r c)) (Fin mS) (Fin mO)
      (Pat (n + mx + mz) × Pat (n + mx + mz)) Δ d)
    (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    (syn : Pat (n + mx + mz) → Pat mS) (out : Pat (n + mx + mz) → Pat mO)
    (dec : Pat mS → Pat mO)
    (hsyn_lin : ∀ u v, syn (u + v) = syn u + syn v)
    (hsyn_ideal : ∀ r0, irunFinalH (parallelCSSSyndromeCirc C r c) r0 () ≠ 0 → syn r0 = 0)
    (hout_lin : ∀ u v, out (u + v) = out u + out v)
    (hdec0 : dec 0 = 0)
    (hsyn_bridge : ∀ (σ : ℕ → Pat (n + mx + mz) × Pat (n + mx + mz)),
      sys.syn (fun ℓ' => σ ℓ'.val) =
        syn (frameH (parallelCSSSyndromeCirc C r c) σ 0 (parallelCSSSyndromeCirc C r c).locs.length).1)
    (hlog_bridge : ∀ (σ : ℕ → Pat (n + mx + mz) × Pat (n + mx + mz)),
      sys.logical (fun ℓ' => σ ℓ'.val) =
        out (frameH (parallelCSSSyndromeCirc C r c) σ 0 (parallelCSSSyndromeCirc C r c).locs.length).1)
    (hmin_dec : ∀ (σ : ℕ → Pat (n + mx + mz) × Pat (n + mx + mz)),
      ∃ τ : LocH (parallelCSSSyndromeCirc C r c) → Pat (n + mx + mz) × Pat (n + mx + mz),
        IsMinWtChoice sys (fun ℓ' => σ ℓ'.val) τ ∧
        dec (syn (frameH (parallelCSSSyndromeCirc C r c) σ 0 (parallelCSSSyndromeCirc C r c).locs.length).1) =
          sys.logical τ)
    {E : Type*} [Fintype E]
    (P : Finset (LocH (parallelCSSSyndromeCirc C r c)) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (adv : AdversaryH (parallelCSSSyndromeCirc C r c) E) (hadv : adv.Valid)
    (env0 : Finset (LocH (parallelCSSSyndromeCirc C r c)) → E → ℂ) (henv : EnvNormalizedH env0) :
    let circ := parallelCSSSyndromeCirc C r c
    let D : Pat (n + mx + mz) → Pat mO := fun rec => out rec + dec (syn rec)
    tvDist (outDistH circ P adv env0 D) (idealDistH circ D) ≤
      ((circ.locs.length : ℝ) / (Δ : ℝ) ^ 2) *
        ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ d / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) :=
  cluster_tv_bound (parallelCSSSyndromeCirc C r c) (parallelCSSSyndromeCirc_cxok C r c)
    hord sys hΔ hd syn out dec hsyn_lin hsyn_ideal hout_lin hdec0 hsyn_bridge hlog_bridge
    hmin_dec P hPlaw hp hLS hr1 adv hadv env0 henv

/-! ## Concrete instantiation on `hgpHamming58` (`[[58, 16, 3]]`) -/

lemma hgpHamming58_parallel_valid : (parallelCSSSyndromeCirc hgpHamming58 7 4).Valid :=
  parallelCSSSyndromeCirc_valid hgpHamming58 hgpHamming58_isLDPC

lemma hgpHamming58_parallel_cxok : CXOkH (parallelCSSSyndromeCirc hgpHamming58 7 4) :=
  parallelCSSSyndromeCirc_cxok hgpHamming58 7 4

lemma hgpHamming58_parallel_depth : (parallelCSSSyndromeCirc hgpHamming58 7 4).ticks.length = 24 := by
  simpa using parallelCSSSyndromeCirc_depth hgpHamming58 7 4

lemma hgpHamming58_parallel_peakLive :
    (parallelCSSSyndromeCirc hgpHamming58 7 4).peakLiveQubits ≤ 79 := by
  simpa using parallelCSSSyndromeCirc_peakLive_le hgpHamming58 (r := 7) (c := 4)

private lemma prepTOrderOK_of_no_prepT {tot : ℕ} (ops : List (OpH tot))
    (hno : ∀ op ∈ ops, ∀ q, op ≠ .prepT q) :
    prepTOrderOK ops = true := by
  unfold prepTOrderOK
  rw [List.all_eq_true]
  intro k _
  have hmem := hno (ops[k.val]) (List.getElem_mem k.isLt)
  cases h : ops[k.val]
  all_goals simp
  exact absurd h (hmem _)

lemma parallelCSSSyndromeCirc_prepTOrderOK {n mx mz : ℕ} (C : CSSCode n mx mz) (r c : ℕ) :
    prepTOrderOK (parallelCSSSyndromeCirc C r c).locs = true := by
  apply prepTOrderOK_of_no_prepT
  intro op hop q hpeq
  subst hpeq
  simp only [CircuitH.locs, List.mem_flatten, List.mem_map, Prod.exists] at hop
  rcases hop with ⟨blk, ⟨tk', k, hmem, rfl⟩, hop⟩
  simp only [List.mem_append] at hop
  rcases hop with hop | hop
  · have hzip := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzip
    have htk : tk' ∈ (parallelCSSSyndromeCirc C r c).ticks :=
      hzip.2.2 ▸ List.getElem_mem hzip.2.1
    simp only [parallelCSSSyndromeCirc, List.append_assoc, List.cons_append, List.nil_append] at htk
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at htk
    rcases htk with rfl | ⟨k1, rfl⟩ | rfl | rfl | ⟨k2, rfl⟩ | rfl
    · simp only [List.mem_append, List.mem_map] at hop
      rcases hop with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · simp [parallelXLayer] at hop
    · simp at hop
    · simp at hop
    · simp [parallelZLayer] at hop
    · simp only [List.mem_append, List.mem_map] at hop
      rcases hop with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · simp [CircuitH.idles] at hop

private lemma list_sum_map_le_touched {tot : ℕ} (tk : List (OpH tot)) :
    tk.length ≤ (CircuitH.touched tk).length := by
  unfold CircuitH.touched
  induction tk with
  | nil => simp
  | cons op rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have h1 : 1 ≤ op.qubits.length := by cases op <;> simp [OpH.qubits]
    omega

lemma valid_locs_length_le {tot : ℕ} (circ : CircuitH tot) (hv : circ.Valid) :
    circ.locs.length ≤ 2 * circ.ticks.length * tot := by
  have hsum : ∀ (B : ℕ) (L : List (List (OpH tot))),
      (∀ blk ∈ L, blk.length ≤ B) → L.flatten.length ≤ L.length * B := by
    intro B L hB
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hB a List.mem_cons_self
      have h2 := ih fun t ht => hB t (List.mem_cons_of_mem a ht)
      omega
  have htk_le : ∀ tk ∈ circ.ticks, tk.length ≤ tot := fun tk htk => by
    have hnd := hv.1 tk htk
    have hsub : (CircuitH.touched tk).toFinset.card ≤ tot := by
      simpa using Finset.card_le_univ (CircuitH.touched tk).toFinset
    have hlen : (CircuitH.touched tk).length = (CircuitH.touched tk).toFinset.card := by
      classical
      exact (List.toFinset_card_of_nodup hnd).symm
    exact (list_sum_map_le_touched tk).trans (hlen ▸ hsub)
  have hblk_le : ∀ blk ∈ circ.ticks.zipIdx.map (fun (tk, k) => tk ++ circ.idles k tk),
      blk.length ≤ 2 * tot := by
    intro blk hblk
    rcases List.mem_map.mp hblk with ⟨⟨tk, k⟩, hmem, rfl⟩
    have hzip := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzip
    have htk : tk ∈ circ.ticks := hzip.2.2 ▸ List.getElem_mem hzip.2.1
    have h1 : tk.length ≤ tot := htk_le tk htk
    have h2 : (circ.idles k tk).length ≤ tot := by
      simp only [CircuitH.idles, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    simp only [List.length_append]
    omega
  have hlen_map : (circ.ticks.zipIdx.map (fun (tk, k) => tk ++ circ.idles k tk)).length =
      circ.ticks.length := by
    simp
  have hres := hsum (2 * tot)
    (circ.ticks.zipIdx.map (fun (tk, k) => tk ++ circ.idles k tk)) hblk_le
  rw [hlen_map] at hres
  simpa [CircuitH.locs, Nat.mul_left_comm, Nat.mul_assoc] using hres

lemma parallelCSSSyndromeCirc_locs_le {n mx mz r c : ℕ} (C : CSSCode n mx mz)
    (hldpc : C.IsLDPC r c) :
    (parallelCSSSyndromeCirc C r c).locs.length ≤
      2 * (2 * (r + c - 1) + 4) * (n + mx + mz) := by
  have h := valid_locs_length_le (parallelCSSSyndromeCirc C r c)
    (parallelCSSSyndromeCirc_valid C hldpc)
  rwa [parallelCSSSyndromeCirc_depth] at h

lemma hgpHamming58_parallel_prepTOrder :
    prepTOrderOK (parallelCSSSyndromeCirc hgpHamming58 7 4).locs = true :=
  parallelCSSSyndromeCirc_prepTOrderOK hgpHamming58 7 4

/-- Non-vacuous concrete cluster-theorem instantiation on the parallel `[[58, 16, 3]]`
hypergraph-product LDPC syndrome circuit `parallelCSSSyndromeCirc hgpHamming58 7 4`. -/
theorem hgpHamming58_parallel_cluster_tv_bound {mS mO Δ : ℕ}
    (sys : LinearFaultSystem (LocH (parallelCSSSyndromeCirc hgpHamming58 7 4))
      (Fin mS) (Fin mO) (Pat (58 + 21 + 21) × Pat (58 + 21 + 21)) Δ 3)
    (hΔ : 1 ≤ Δ)
    (syn : Pat (58 + 21 + 21) → Pat mS)
    (out : Pat (58 + 21 + 21) → Pat mO)
    (dec : Pat mS → Pat mO)
    (hsyn_lin : ∀ u v, syn (u + v) = syn u + syn v)
    (hsyn_ideal : ∀ r0, irunFinalH (parallelCSSSyndromeCirc hgpHamming58 7 4) r0 () ≠ 0 → syn r0 = 0)
    (hout_lin : ∀ u v, out (u + v) = out u + out v)
    (hdec0 : dec 0 = 0)
    (hsyn_bridge : ∀ (σ : ℕ → Pat (58 + 21 + 21) × Pat (58 + 21 + 21)),
      sys.syn (fun ℓ' => σ ℓ'.val) =
        syn (frameH (parallelCSSSyndromeCirc hgpHamming58 7 4) σ 0
          (parallelCSSSyndromeCirc hgpHamming58 7 4).locs.length).1)
    (hlog_bridge : ∀ (σ : ℕ → Pat (58 + 21 + 21) × Pat (58 + 21 + 21)),
      sys.logical (fun ℓ' => σ ℓ'.val) =
        out (frameH (parallelCSSSyndromeCirc hgpHamming58 7 4) σ 0
          (parallelCSSSyndromeCirc hgpHamming58 7 4).locs.length).1)
    (hmin_dec : ∀ (σ : ℕ → Pat (58 + 21 + 21) × Pat (58 + 21 + 21)),
      ∃ τ : LocH (parallelCSSSyndromeCirc hgpHamming58 7 4) →
          Pat (58 + 21 + 21) × Pat (58 + 21 + 21),
        IsMinWtChoice sys (fun ℓ' => σ ℓ'.val) τ ∧
        dec (syn (frameH (parallelCSSSyndromeCirc hgpHamming58 7 4) σ 0
          (parallelCSSSyndromeCirc hgpHamming58 7 4).locs.length).1) = sys.logical τ)
    {E : Type*} [Fintype E]
    (P : Finset (LocH (parallelCSSSyndromeCirc hgpHamming58 7 4)) → ℝ)
    (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (adv : AdversaryH (parallelCSSSyndromeCirc hgpHamming58 7 4) E) (hadv : adv.Valid)
    (env0 : Finset (LocH (parallelCSSSyndromeCirc hgpHamming58 7 4)) → E → ℂ)
    (henv : EnvNormalizedH env0) :
    let circ := parallelCSSSyndromeCirc hgpHamming58 7 4
    let D : Pat (58 + 21 + 21) → Pat mO := fun rec => out rec + dec (syn rec)
    tvDist (outDistH circ P adv env0 D) (idealDistH circ D) ≤
      ((circ.locs.length : ℝ) / (Δ : ℝ) ^ 2) *
        ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ 3 / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p)) :=
  parallelCSS_cluster_tv_bound hgpHamming58 hgpHamming58_isLDPC
    hgpHamming58_parallel_prepTOrder sys hΔ (by omega) syn out dec hsyn_lin hsyn_ideal
    hout_lin hdec0 hsyn_bridge hlog_bridge hmin_dec P hPlaw hp hLS hr1 adv hadv env0 henv

end ParallelLDPC

end HR
end FTQC


