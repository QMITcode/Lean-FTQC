/-
Stage 3, part S3: substitution of covers, two levels.

Level-1 events `e i` (`i : ι`, e.g. inner decoding events at positions `i`) are events on
physical fault patterns `F : Finset S`. A composite event `E` is covered AT LEVEL 1 by a
family `HH` of sets of level-1 events if every `F ∈ E` makes all events of some `H ∈ HH`
occur. Its level-1 weight is the stage-1 weight `weight v HH = ∑_{H} ∏_{i ∈ H} v i`.
If each level-1 event is covered by physical sources (and events at different positions use
disjoint physical sources), then `E` is covered by physical sources with weight at most
`weight u HH`, `u i :=` the physical cover weight of `e i`; hence at most `weight v HH` when
`u ≤ v`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus

namespace FTQC

open Finset

namespace Substitution

open CoverAlgebra FilterCalculus

variable {S : Type*} [DecidableEq S] {ι : Type*} [DecidableEq ι]

/-- `E` is covered at level 1 by `HH`: every `F ∈ E` makes all `e i`, `i ∈ H`, occur, for
some `H ∈ HH`. -/
def Covered1 (e : ι → Finset (Finset S)) (E : Finset (Finset S)) (HH : Finset (Finset ι)) :
    Prop :=
  ∀ F ∈ E, ∃ H ∈ HH, ∀ i ∈ H, F ∈ e i

/-- The event "all level-1 events of `H` occur". -/
def allE [Fintype S] (e : ι → Finset (Finset S)) (H : Finset ι) : Finset (Finset S) :=
  univ.filter fun F => ∀ i ∈ H, F ∈ e i

omit [DecidableEq ι] in
lemma mem_allE [Fintype S] {e : ι → Finset (Finset S)} {H : Finset ι} {F : Finset S} :
    F ∈ allE e H ↔ ∀ i ∈ H, F ∈ e i := by
  unfold allE; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The level-1 pattern of a physical pattern `F`: the set of level-1 events that occur. -/
def pattern [Fintype ι] (e : ι → Finset (Finset S)) (F : Finset S) : Finset ι :=
  univ.filter fun i => F ∈ e i

/-- `Covered1` is literally the stage-1 notion `Covered`, one level up: `E` is covered at
level 1 by `HH` iff the set of level-1 patterns of `E` is covered by `HH` (as an event on
the source set `ι`). -/
lemma covered1_iff [Fintype ι] {e : ι → Finset (Finset S)}
    {E : Finset (Finset S)} {HH : Finset (Finset ι)} :
    Covered1 e E HH ↔ Covered (E.image (pattern e)) HH := by
  constructor
  · intro h X hX
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨H, hH, hall⟩ := h F hF
    exact ⟨H, hH, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩⟩
  · intro h F hF
    obtain ⟨H, hH, hsub⟩ := h _ (Finset.mem_image_of_mem _ hF)
    exact ⟨H, hH, fun i hi => (Finset.mem_filter.mp (hsub hi)).2⟩

/-! ### Joint form: level-1 events with joint physical covers -/

omit [DecidableEq ι] in
/-- Substitution, joint form. If for every `H ∈ HH` the event "all of `H`" has a physical
cover `GG H` inside `T` of weight `≤ ∏_{i∈H} v i` (level-1 events are local-stochastic with
rates `v`; no disjointness needed), then `E` has a physical cover inside `T` of weight
`≤ weight v HH`. -/
theorem subst_joint [Fintype S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {e : ι → Finset (Finset S)} {E : Finset (Finset S)} {HH : Finset (Finset ι)}
    {v : ι → ℝ} {T : Finset S} (h1 : Covered1 e E HH) (GG : Finset ι → Finset (Finset S))
    (hc : ∀ H ∈ HH, Covered (allE e H) (GG H)) (hs : ∀ H ∈ HH, ∀ G ∈ GG H, G ⊆ T)
    (hwt : ∀ H ∈ HH, weight w (GG H) ≤ wpow v H) :
    Covered E (HH.biUnion GG) ∧ (∀ G ∈ HH.biUnion GG, G ⊆ T) ∧
      weight w (HH.biUnion GG) ≤ weight v HH := by
  refine ⟨covered_biUnion (Ev := fun H => allE e H) (fun F hF => ?_) hc, fun G hG => ?_, ?_⟩
  · obtain ⟨H, hH, hall⟩ := h1 F hF
    exact ⟨H, hH, mem_allE.mpr hall⟩
  · obtain ⟨H, hH, hG'⟩ := Finset.mem_biUnion.mp hG
    exact hs H hH G hG'
  · exact (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum hwt)

/-! ### Disjoint form: one physical cover per level-1 event -/

/-- Product of per-event covers on disjoint sources: "all of `H`" is covered inside
`⋃_{i∈H} T i` with weight exactly `∏_{i∈H} weight (GG i)`. -/
theorem allE_cover [Fintype S] {w : S → ℝ} {e : ι → Finset (Finset S)}
    (GG : ι → Finset (Finset S)) (T : ι → Finset S)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hc : ∀ i, Covered (e i) (GG i)) (hs : ∀ i, ∀ G ∈ GG i, G ⊆ T i) :
    ∀ H : Finset ι, ∃ GH : Finset (Finset S), Covered (allE e H) GH ∧
      (∀ G ∈ GH, G ⊆ H.biUnion T) ∧ weight w GH = ∏ i ∈ H, weight w (GG i) := by
  intro H
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, covered_singleton_empty _, fun G hG => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hG]; exact Finset.empty_subset _
    · rw [weight_singleton_empty, Finset.prod_empty]
  | insert a H ha ih =>
    obtain ⟨GH, c, sGH, wGH⟩ := ih
    have hd : Disjoint (T a) (H.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hT a i (fun h => ha (h ▸ hi))
    refine ⟨pairFam (GG a) GH, ?_, ?_, ?_⟩
    · have hcov : Covered (e a ∩ allE e H) (pairFam (GG a) GH) := cover_inter (hc a) c
      intro F hF
      have hall := mem_allE.mp hF
      exact hcov F (Finset.mem_inter.mpr ⟨hall a (Finset.mem_insert_self a H),
        mem_allE.mpr fun i hi => hall i (Finset.mem_insert_of_mem hi)⟩)
    · intro G hG
      rw [Finset.biUnion_insert]
      exact pairFam_subset (hs a) sGH G hG
    · rw [L3_weight_eq (hs a) sGH hd, wGH, Finset.prod_insert ha]

/-- Substitution, disjoint form (the statement of S3). Level-1 events at different positions
have physical covers on disjoint sources `T i`. Then `E` (covered at level 1 by `HH`) is
covered inside `⋃_i T i` with weight at most the level-1 weight expression with each
level-1 weight replaced by its physical cover weight. -/
theorem subst_disjoint [Fintype S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {e : ι → Finset (Finset S)} {E : Finset (Finset S)} {HH : Finset (Finset ι)}
    (h1 : Covered1 e E HH) (GG : ι → Finset (Finset S)) (T : ι → Finset S)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hc : ∀ i, Covered (e i) (GG i)) (hs : ∀ i, ∀ G ∈ GG i, G ⊆ T i) :
    ∃ GG' : Finset (Finset S), Covered E GG' ∧
      (∀ G ∈ GG', ∃ H ∈ HH, G ⊆ H.biUnion T) ∧
      weight w GG' ≤ weight (fun i => weight w (GG i)) HH := by
  classical
  choose GH hcH hsH hwH using allE_cover (w := w) (e := e) GG T hT hc hs
  refine ⟨HH.biUnion GH, covered_biUnion (Ev := fun H => allE e H) (fun F hF => ?_)
    (fun H _ => hcH H), fun G hG => ?_, ?_⟩
  · obtain ⟨H, hH, hall⟩ := h1 F hF
    exact ⟨H, hH, mem_allE.mpr hall⟩
  · obtain ⟨H, hH, hG'⟩ := Finset.mem_biUnion.mp hG
    exact ⟨H, hH, hsH H G hG'⟩
  · refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [hwH H]
    rfl

omit [DecidableEq S] [DecidableEq ι] in
/-- Monotonicity of the level-1 weight expression in the level-1 weights. -/
lemma weight_mono {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i)
    (HH : Finset (Finset ι)) : weight u HH ≤ weight v HH :=
  Finset.sum_le_sum fun _ _ =>
    Finset.prod_le_prod (fun i _ => hu i) (fun i _ => huv i)

/-- Substitution with level-1 rates: if each level-1 event's physical cover has weight
`≤ v i`, the composite event has a physical cover of weight `≤ weight v HH`, and
`Pr[E] ≤ weight v HH` for every local-stochastic law with rates `w`. -/
theorem subst_rates [Fintype S] {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F)
    (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {e : ι → Finset (Finset S)} {E : Finset (Finset S)} {HH : Finset (Finset ι)}
    (h1 : Covered1 e E HH) (GG : ι → Finset (Finset S)) (T : ι → Finset S)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hc : ∀ i, Covered (e i) (GG i)) (hs : ∀ i, ∀ G ∈ GG i, G ⊆ T i)
    {v : ι → ℝ} (hv : ∀ i, weight w (GG i) ≤ v i) :
    (∃ GG' : Finset (Finset S), Covered E GG' ∧
      (∀ G ∈ GG', ∃ H ∈ HH, G ⊆ H.biUnion T) ∧ weight w GG' ≤ weight v HH) ∧
    Pr P E ≤ weight v HH := by
  obtain ⟨GG', c, s, wt⟩ := subst_disjoint hw h1 GG T hT hc hs
  have wt' := wt.trans (weight_mono (fun i => weight_nonneg hw _) hv HH)
  exact ⟨⟨GG', c, s, wt'⟩, (L1_cover_bound hP hLS c).trans wt'⟩

/-- Level-1 local stochasticity from per-event covers on disjoint sources: the level-1
events `e` satisfy, for every `H`, "all of `H`" covered with weight `≤ ∏_{i∈H} v i`, i.e.
they are a local-stochastic process at level 1 with rates `v`; so any level-1 statement
proved with stage-1/2 covers on the source set `ι` can be pushed down (`subst_joint`). -/
theorem level1_LS [Fintype S] {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F)
    (hLS : LS P w) (hw : ∀ s, 0 ≤ w s) {e : ι → Finset (Finset S)}
    (GG : ι → Finset (Finset S)) (T : ι → Finset S)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hc : ∀ i, Covered (e i) (GG i)) (hs : ∀ i, ∀ G ∈ GG i, G ⊆ T i)
    {v : ι → ℝ} (hv : ∀ i, weight w (GG i) ≤ v i) (H : Finset ι) :
    Pr P (allE e H) ≤ wpow v H := by
  obtain ⟨GH, c, -, wGH⟩ := allE_cover (w := w) (e := e) GG T hT hc hs H
  refine (L1_cover_bound hP hLS c).trans ?_
  rw [wGH]
  exact Finset.prod_le_prod (fun i _ => weight_nonneg hw _) (fun i _ => hv i)

/-- From a cover AT LEVEL 1 in the stage-1 sense (an event `E1` on level-1 patterns, i.e. on
the source set `ι`, covered by `HH`) to `Covered1` of the physical event "the level-1
pattern lies in `E1`". This is how a statement proved with the stage-1/2/3 calculus on the
source set `ι` (e.g. the outer tree theorem with inner decoding events as sources) feeds
`subst_disjoint` / `subst_rates`. -/
lemma covered1_of_level1 [Fintype S] [Fintype ι] {e : ι → Finset (Finset S)}
    {E1 HH : Finset (Finset ι)} (h : Covered E1 HH) :
    Covered1 e (univ.filter fun F => pattern e F ∈ E1) HH := by
  intro F hF
  obtain ⟨H, hH, hsub⟩ := h _ (Finset.mem_filter.mp hF).2
  exact ⟨H, hH, fun i hi => (Finset.mem_filter.mp (hsub hi)).2⟩

end Substitution

#print axioms Substitution.covered1_iff
#print axioms Substitution.subst_joint
#print axioms Substitution.allE_cover
#print axioms Substitution.subst_disjoint
#print axioms Substitution.subst_rates
#print axioms Substitution.level1_LS
#print axioms Substitution.covered1_of_level1

end FTQC
