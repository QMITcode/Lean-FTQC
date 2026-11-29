/-
Stage 11A, part 6: first discharges of `GoodCR` for the outer trees (the region inclusions of
the leaf and of every node, for the cone `reg = regO` of every event), the admissibility side
condition `OK2` for `zero2T`, `plus2T`, and the transport of the cone data to a larger event
type (`OConeR.mapE`, `ph_mapE`).

Not discharged here (they need an injective global embedding and the address structure, or
the numbers of the next stage): the cross-column disjointness fields of `GoodCR`, the fields
"measurement cones avoid `St0c p k c'` for `c' ≠ c`", `B_base`, and all numeric fields.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedTwoG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Steane.SteaneInstance
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf
import FTQC.Factory.FactoryOuterModel
import FTQC.Factory.FactoryOuterStep
import FTQC.Factory.FactoryOuterTree
import FTQC.Factory.FactoryOuterPack

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/- The source sets of the inner ancilla trees are large computable expressions; keep them
opaque to `whnf` in this file (their membership is handled by `sub_rdsR`). -/
attribute [local irreducible] OCtx.rdsR OCtx.locsL

/-! ## 1. The trees of the instance satisfy `OK2` -/

theorem ok2_zero2T : OK2 false Steane.zero2T := by
  simp [Steane.zero2T, Steane.np2, Steane.leaf2, OK2, wminOf]

theorem ok2_plus2T : OK2 true Steane.plus2T := by
  simp [Steane.plus2T, Steane.np2, Steane.leaf2, OK2, wminOf]

/-! ## 2. Symbolic facts on the leaf cones -/

/-- first-round cones use only the ops before the second round; their readings are the NEW
data ancillas and the first-round ancillas -/
theorem r1_cone_ops : ∀ (kind2 s : Bool) (b : Fin 7),
    (∀ q ∈ (ecOf (leafProg kind2) (r1 s b)).cls, q.1 < 40) ∧
    (∀ q ∈ (ecOf (leafProg kind2) (r1 s b)).slots, q.1 < 7 ∨ (26 ≤ q.1 ∧ q.1 < 40)) := by
  decide +kernel

/-- second-round cones of block `b` use the ops before the second round and the second-round
ops of block `b` -/
theorem r2_cone_ops : ∀ (kind2 s : Bool) (b : Fin 7),
    (∀ q ∈ (ecOf (leafProg kind2) (r2 s b)).cls,
      q.1 < 40 ∨ q.1 = r2 false b ∨ q.1 = r2 true b) ∧
    (∀ q ∈ (ecOf (leafProg kind2) (r2 s b)).slots,
      (q.1 < 7 ∨ (26 ≤ q.1 ∧ q.1 < 40)) ∨ q.1 = r2 false b ∨ q.1 = r2 true b) := by
  decide +kernel

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

/-- the cone of an inner event (`TwoLevelC.RegE` with `R1 = R1f`) -/
noncomputable def regO (t : T2T) (e : OEv) : Finset S :=
  univ.biUnion (X.Loc1 t e) ∪ (X.anc1 t e).toFinset.biUnion (R1f X.kA X.embA X.adv)

variable {X}

lemma mem_Lc_leaf {p : TPos} {K : ICone} {i : Fin 7} {ℓ : S} (h : ℓ ∈ (X.leafM p).Lc K () i) :
    ∃ κ ∈ K.cls, X.embO (.leaf p κ i) = ℓ := by
  rcases Model.mem_Lc.mp h with h | ⟨q, _, hq⟩
  · exact h
  · simp [leafM] at hq

lemma mem_Ac_leaf {p : TPos} {K : ICone} {a : ORd × Bool} (h : a ∈ (X.leafM p).Ac K ()) :
    ∃ q ∈ K.slots, (ORd.leaf p q.1, q.2) = a := by
  rcases Model.mem_Ac.mp h with h | ⟨q, _, hq⟩
  · exact h
  · simp [leafM] at hq

lemma mem_Lc_step {x : Bool} {p : TPos} {k : ℕ} {sA sB : Stat S} {inA inB : Hon S} {K : ICone}
    {c i : Fin 7} {ℓ : S} (h : ℓ ∈ (X.stepM x p k sA sB inA inB).Lc K c i) :
    (∃ κ ∈ K.cls, X.embO (.step p k κ c i) = ℓ) ∨
      ∃ q ∈ K.k2, ℓ ∈ (if q.1 = 0 then sA.1 c q.2 i else if q.1 = 1 then sB.1 c q.2 i else ∅) :=
  Model.mem_Lc.mp h

lemma mem_Ac_step {x : Bool} {p : TPos} {k : ℕ} {sA sB : Stat S} {inA inB : Hon S} {K : ICone}
    {c : Fin 7} {a : ORd × Bool} (h : a ∈ (X.stepM x p k sA sB inA inB).Ac K c) :
    (∃ q ∈ K.slots, (ORd.step p k q.1 c, q.2) = a) ∨
      ∃ q ∈ K.k2, a ∈ (if q.1 = 0 then sA.2 c q.2 else if q.1 = 1 then sB.2 c q.2 else []) :=
  Model.mem_Ac.mp h

lemma mem_locsL {p : TPos} {ks : Finset ℕ} {κ : ℕ × Bool} (h : κ.1 ∈ ks) (i : Fin 7) :
    X.embO (.leaf p κ i) ∈ X.locsL p ks := by
  unfold locsL
  exact Finset.mem_biUnion.mpr ⟨κ.1, h, Finset.mem_image.mpr ⟨(κ.2, i), Finset.mem_univ _, rfl⟩⟩

lemma locsL_union (p : TPos) (ks ks' : Finset ℕ) :
    X.locsL p (ks ∪ ks') = X.locsL p ks ∪ X.locsL p ks' := by
  unfold locsL; rw [Finset.union_biUnion]

lemma rdsR_union (rs rs' : Finset ORd) : X.rdsR (rs ∪ rs') = X.rdsR rs ∪ X.rdsR rs' := by
  unfold rdsR; rw [Finset.union_biUnion]

lemma sub_rdsR {rs : Finset ORd} {r : ORd} (h : r ∈ rs) (s : Bool) :
    R1f X.kA X.embA X.adv (r, s) ⊆ X.rdsR rs := by
  unfold rdsR
  intro y hy
  refine Finset.mem_biUnion.mpr ⟨r, h, ?_⟩
  cases s
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ hy

lemma mem_SrcR {p : TPos} {k : ℕ} {c : Fin 7} {κ : ℕ × Bool} (h : κ.1 = 4 ∨ κ.1 = 5) (i : Fin 7) :
    X.embO (.step p k κ c i) ∈ X.SrcR p k c := by
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨κ.1, ?_, Finset.mem_image.mpr
    ⟨(κ.2, i), Finset.mem_univ _, rfl⟩⟩)
  rcases h with h | h <;> simp [h]

lemma rd_SrcR {p : TPos} {k : ℕ} {c : Fin 7} {j : ℕ} (h : j = 4 ∨ j = 5) (s : Bool) :
    R1f X.kA X.embA X.adv (ORd.step p k j c, s) ⊆ X.SrcR p k c := by
  refine (X.sub_rdsR ?_ s).trans Finset.subset_union_right
  rcases h with h | h <;> simp [h]

/-! ## 3. The latest-step cone lies in `lastT` -/

variable {t : T2T} {ev : OEv → Finset (Finset S)}

/-- **The latest-step cone of a delivered block lies in its `lastT` region** (locations and the
sources of its readings, at the same column). -/
theorem stat_sub_last (t' : T2T) (p : TPos) (hp : subAtG t p = some t') (c : Fin 7) (s : Bool) :
    (∀ i, (X.stat t' p).1 c s i ⊆ lastT (X.phT t ev) t'.forget p c) ∧
    (∀ a ∈ (X.stat t' p).2 c s, R1f X.kA X.embA X.adv a ⊆ lastT (X.phT t ev) t'.forget p c) := by
  cases t' with
  | leaf pi mu =>
    have hL := leaf_last X.kind2 c
    have e : lastT (X.phT t ev) (TTreeG.leaf pi mu).forget p c = X.leafLR p c := by
      show (X.ocT t).leafL p c = _
      exact X.ocT_leafL hp c
    rw [e]
    refine ⟨fun i ℓ hℓ => ?_, fun a ha => ?_⟩
    · obtain ⟨κ, hκ, rfl⟩ := mem_Lc_leaf hℓ
      refine Finset.mem_union_left _ (X.mem_locsL ?_ i)
      cases s
      · rw [hL.1] at hκ; simp at hκ; rcases hκ with rfl | rfl | rfl <;> simp
      · rw [hL.2] at hκ; simp at hκ; rcases hκ with rfl | rfl <;> simp
    · obtain ⟨q, hq, rfl⟩ := mem_Ac_leaf ha
      refine (X.sub_rdsR ?_ q.2).trans Finset.subset_union_right
      refine Finset.mem_image.mpr ⟨q.1, ?_, rfl⟩
      cases s
      · rw [hL.1] at hq; simp at hq; rcases hq with rfl | rfl <;> simp
      · rw [hL.2] at hq; simp at hq; subst hq; simp
  | node x np l r =>
    have hS := step_last x
    have e : lastT (X.phT t ev) (TTreeG.node x np l r).forget p c =
        (range np.K).biUnion fun k => X.SrcR p k c := by
      show ((range np.K).biUnion fun k => (X.ocT t).Src p k c) = _
      refine Finset.biUnion_congr rfl fun k hk => ?_
      exact X.ocT_Src (isAttAt_of hp (Finset.mem_range.mp hk)) c
    rw [e]
    refine ⟨fun i ℓ hℓ => ?_, fun a ha => ?_⟩
    · obtain ⟨k, hk, hℓ⟩ := Finset.mem_biUnion.mp hℓ
      refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
      rcases mem_Lc_step hℓ with ⟨κ, hκ, rfl⟩ | ⟨q, hq, _⟩
      · refine X.mem_SrcR ?_ i
        cases s
        · rw [hS.1] at hκ; simp at hκ; rcases hκ with rfl | rfl | rfl <;> simp
        · rw [hS.2] at hκ; simp at hκ; rcases hκ with rfl | rfl <;> simp
      · cases s
        · rw [hS.1] at hq; simp at hq
        · rw [hS.2] at hq; simp at hq
    · obtain ⟨k, hk, ha⟩ := List.mem_flatMap.mp ha
      refine fun y hy => Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (List.mem_range.mp hk), ?_⟩
      rcases mem_Ac_step ha with ⟨q, hq, rfl⟩ | ⟨q, hq, _⟩
      · refine X.rd_SrcR ?_ q.2 hy
        cases s
        · rw [hS.1] at hq; simp at hq; rcases hq with rfl | rfl <;> simp
        · rw [hS.2] at hq; simp at hq; subst hq; simp
      · cases s
        · rw [hS.1] at hq; simp at hq
        · rw [hS.2] at hq; simp at hq

/-! ## 4. Region inclusions of `GoodCR` -/


lemma regO_leaf (p : TPos) (k : ℕ) : X.regO t (.leaf p k) =
    univ.biUnion ((X.leafM p).Lc (ecOf (leafProg X.kind2) k) ()) ∪
      ((X.leafM p).Ac (ecOf (leafProg X.kind2) k) ()).toFinset.biUnion (R1f X.kA X.embA X.adv) :=
  rfl

/-- a leaf cone whose classes and readings come from a set of ops lies in their region -/
lemma leaf_cone_sub (p : TPos) (K : ICone) (ks : Finset ℕ) (rs : Finset ℕ)
    (hcl : ∀ q ∈ K.cls, q.1 ∈ ks) (hsl : ∀ q ∈ K.slots, q.1 ∈ rs) :
    univ.biUnion ((X.leafM p).Lc K ()) ∪
      ((X.leafM p).Ac K ()).toFinset.biUnion (R1f X.kA X.embA X.adv) ⊆
        X.locsL p ks ∪ X.rdsR (rs.image (ORd.leaf p)) := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨κ, hκ, rfl⟩ := mem_Lc_leaf hi
    exact Finset.mem_union_left _ (X.mem_locsL (hcl κ hκ) i)
  · obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨q, hq, rfl⟩ := mem_Ac_leaf (List.mem_toFinset.mp ha)
    exact Finset.mem_union_right _
      (X.sub_rdsR (Finset.mem_image.mpr ⟨q.1, hsl q hq, rfl⟩) q.2 hy)

/-- leaf: the junk (first-round) cones lie in `leafT` -/
theorem leaf_junk_sub {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (s : Bool) :
    ∀ e ∈ (X.ocT t).leafJE p s, X.regO t e ⊆ (X.ocT t).leafT p := by
  intro e he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp he
  have h := r1_cone_ops X.kind2 s b
  rw [X.regO_leaf, X.ocT_leafT hp]
  unfold leafTR
  refine X.leaf_cone_sub p (ecOf (leafProg X.kind2) (r1 s b)) (range 40) (range 7 ∪ Ico 26 40)
    (fun q hq => Finset.mem_range.mpr (h.1 q hq)) (fun q hq => ?_)
  rcases h.2 q hq with h' | h'
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr h')
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr h')

/-- leaf: the last-dirt (second-round) cones of block `c` lie in `leafT ∪ leafL c` (R5) -/
theorem leaf_last_sub {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (s : Bool) (c : Fin 7) :
    ∀ e ∈ (X.ocT t).leafDlE p s c, X.regO t e ⊆ (X.ocT t).leafT p ∪ (X.ocT t).leafL p c := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  have h := r2_cone_ops X.kind2 s c
  rw [X.regO_leaf, X.ocT_leafT hp, X.ocT_leafL hp]
  unfold leafTR leafLR
  refine (X.leaf_cone_sub p (ecOf (leafProg X.kind2) (r2 s c)) (range 40 ∪ {r2 false c, r2 true c})
    ((range 7 ∪ Ico 26 40) ∪ {r2 false c, r2 true c}) (fun q hq => ?_) (fun q hq => ?_)).trans ?_
  · rcases h.1 q hq with h' | h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h')
    · rw [h']; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rw [h']; exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rcases h.2 q hq with (h' | h') | h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h'))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr h'))
    · rw [h']; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rw [h']; exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [X.locsL_union, Finset.image_union, X.rdsR_union]
    intro y hy
    rcases Finset.mem_union.mp hy with h | h <;> rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

theorem st0c_sub (p : TPos) (k : ℕ) (c : Fin 7) : (X.ocT t).St0c p k c ⊆ (X.ocT t).St0 p k := by
  by_cases h : isAttAt t p k = true
  · rw [X.ocT_St0c h, X.ocT_St0 h]
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_union_left _ hy⟩
  · have h' : (X.ocT t).St0c p k c = ∅ := by
      show (if isAttAt t p k then X.St0cR p k c else ∅) = ∅
      rw [if_neg h]
    rw [h']; exact Finset.empty_subset _

lemma cx_St0 (p : TPos) (k : ℕ) (c i : Fin 7) : X.embO (.step p k (2, false) c i) ∈ X.St0R p k :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

lemma meas_St0 (p : TPos) (k : ℕ) (c i : Fin 7) : X.embO (.step p k (3, true) c i) ∈ X.St0R p k :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

lemma cx_St0c (p : TPos) (k : ℕ) (c i : Fin 7) : X.embO (.step p k (2, false) c i) ∈ X.St0cR p k c :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- the outer-reading part of a step cone: inside the inputs' `lastT` -/
lemma k2_sub {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos} {k : ℕ} {c : Fin 7}
    (hp : subAtG t p = some (.node x np l r)) (hk : k < np.K)
    {q : ℕ × Bool} (hq : q.1 = 0 ∨ q.1 = 1) :
    (∀ i, (if q.1 = 0 then (X.stat l ((false, k) :: p)).1 c q.2 i
      else if q.1 = 1 then (X.stat r ((true, k) :: p)).1 c q.2 i else ∅) ⊆
        lastT (X.phT t ev) l.forget ((false, k) :: p) c ∪
          lastT (X.phT t ev) r.forget ((true, k) :: p) c) ∧
    (∀ a ∈ (if q.1 = 0 then (X.stat l ((false, k) :: p)).2 c q.2
      else if q.1 = 1 then (X.stat r ((true, k) :: p)).2 c q.2 else []),
      R1f X.kA X.embA X.adv a ⊆ lastT (X.phT t ev) l.forget ((false, k) :: p) c ∪
          lastT (X.phT t ev) r.forget ((true, k) :: p) c) := by
  have hl : subAtG t ((false, k) :: p) = some l := by simpa using subAtG_child hp hk false
  have hr : subAtG t ((true, k) :: p) = some r := by simpa using subAtG_child hp hk true
  rcases hq with h | h
  · simp only [h, if_true]
    exact ⟨fun i => ((stat_sub_last (t := t) (ev := ev) l _ hl c q.2).1 i).trans
        Finset.subset_union_left,
      fun a ha => ((stat_sub_last (t := t) (ev := ev) l _ hl c q.2).2 a ha).trans
        Finset.subset_union_left⟩
  · simp only [h, show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
    exact ⟨fun i => ((stat_sub_last (t := t) (ev := ev) r _ hr c q.2).1 i).trans
        Finset.subset_union_right,
      fun a ha => ((stat_sub_last (t := t) (ev := ev) r _ hr c q.2).2 a ha).trans
        Finset.subset_union_right⟩

/-- node: the partner-measurement cones of column `c` lie in
`St0 ∪ lastT(survivor) c ∪ lastT(partner) c` (R3) -/
theorem meas_sub {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) (c : Fin 7) :
    ∀ e ∈ (X.ocT t).measE p k c, X.regO t e ⊆ (X.ocT t).St0 p k ∪
      lastT (X.phT t ev) l.forget ((false, k) :: p) c ∪
      lastT (X.phT t ev) r.forget ((true, k) :: p) c := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  have hc := step_cones
  have hK : ecOf (stepProg x) 3 = ⟨[(2, false), (3, true)], [], [(1, x), (0, x)]⟩ := by
    cases x
    · exact hc.1
    · exact hc.2.2.2.1
  rw [X.ocT_St0 (isAttAt_of hp hk)]
  intro y hy
  simp only [regO, Loc1, anc1, hp] at hy
  rw [hK] at hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    rcases mem_Lc_step hi with ⟨κ, hκ, rfl⟩ | ⟨q, hq, hq'⟩
    · simp at hκ
      rcases hκ with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (X.cx_St0 p k c i))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (X.meas_St0 p k c i))
    · have hq01 : q.1 = 0 ∨ q.1 = 1 := by simp at hq; rcases hq with rfl | rfl <;> simp
      have := (k2_sub (t := t) (ev := ev) hp hk hq01).1 i hq'
      rw [Finset.union_assoc]
      exact Finset.mem_union_right _ this
  · obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hy
    rcases mem_Ac_step (List.mem_toFinset.mp ha) with ⟨q, hq, _⟩ | ⟨q, hq, hq'⟩
    · simp at hq
    · have hq01 : q.1 = 0 ∨ q.1 = 1 := by simp at hq; rcases hq with rfl | rfl <;> simp
      have := (k2_sub (t := t) (ev := ev) hp hk hq01).2 a hq' hy
      rw [Finset.union_assoc]
      exact Finset.mem_union_right _ this

/-- node: the survivor-correction cones of either sector at column `c` lie in
`freshR (Src) (lastT surv) (lastT partner) (St0c) c` (R4) -/
theorem fresh_sub {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) (s : Bool) (c : Fin 7) :
    ∀ e ∈ (X.ocT t).freshE p k s c, X.regO t e ⊆ freshR ((X.ocT t).Src p k)
      (lastT (X.phT t ev) l.forget ((false, k) :: p))
      (lastT (X.phT t ev) r.forget ((true, k) :: p)) ((X.ocT t).St0c p k) c := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  have hc := step_cones
  have hK : ∃ K : ICone, ecOf (stepProg x) (fe s) = K ∧
      (∀ κ ∈ K.cls, κ = (2, false) ∨ κ.1 = 4 ∨ κ.1 = 5) ∧
      (∀ q ∈ K.slots, q.1 = 4 ∨ q.1 = 5) ∧ (∀ q ∈ K.k2, q.1 = 0 ∨ q.1 = 1) := by
    refine ⟨_, rfl, ?_⟩
    cases x <;> cases s <;> simp only [fe, Bool.false_eq_true, if_false, if_true] <;>
      first | rw [hc.2.1] | rw [hc.2.2.1] | rw [hc.2.2.2.2.1] | rw [hc.2.2.2.2.2]
    all_goals decide
  obtain ⟨K, hKe, hcl, hsl, hk2⟩ := hK
  have hA := isAttAt_of hp hk
  have eS : (X.ocT t).Src p k = X.SrcR p k := funext fun c => X.ocT_Src hA c
  have eC : (X.ocT t).St0c p k = X.St0cR p k := funext fun c => X.ocT_St0c hA c
  rw [eS, eC]
  have hsub : lastT (X.phT t ev) l.forget ((false, k) :: p) c ∪
      lastT (X.phT t ev) r.forget ((true, k) :: p) c ⊆ freshR (X.SrcR p k)
        (lastT (X.phT t ev) l.forget ((false, k) :: p))
        (lastT (X.phT t ev) r.forget ((true, k) :: p)) (X.St0cR p k) c := by
    intro y hy
    unfold freshR
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  intro y hy
  simp only [regO, Loc1, anc1, hp] at hy
  rw [hKe] at hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    rcases mem_Lc_step hi with ⟨κ, hκ, rfl⟩ | ⟨q, hq, hq'⟩
    · unfold freshR
      rcases hcl κ hκ with h | h | h
      · subst h; exact Finset.mem_union_right _ (X.cx_St0c p k c i)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (X.mem_SrcR (Or.inl h) i)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (X.mem_SrcR (Or.inr h) i)))
    · exact hsub ((k2_sub (t := t) (ev := ev) hp hk (hk2 q hq)).1 i hq')
  · obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hy
    rcases mem_Ac_step (List.mem_toFinset.mp ha) with ⟨q, hq, rfl⟩ | ⟨q, hq, hq'⟩
    · unfold freshR
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (X.rd_SrcR (hsl q hq) q.2 hy)))
    · exact hsub ((k2_sub (t := t) (ev := ev) hp hk (hk2 q hq)).2 a hq' hy)

/-- node: the rejecting cones lie in the attempt's old region -/
theorem rej_sub {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) :
    ∀ e ∈ (X.ocT t).rejE p k, X.regO t e ⊆ attOld (X.phT t ev) l.forget r.forget p k := by
  intro e he
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp he
  intro y hy
  have h := meas_sub (ev := ev) hp hk c _ (Finset.mem_singleton_self _) hy
  unfold attOld oldR
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)))

end OCtx

/-! ## 5. Transport of the cone data to a larger event type -/

section Map

variable {S : Type*} [DecidableEq S] [Fintype S] {ι ι' : Type*} [DecidableEq ι']

/-- the cone data with every event renamed by `f` -/
def _root_.FTQC.Columns.OConeR.mapE (oc : OConeR S ι (Fin 7)) (f : ι ↪ ι') : OConeR S ι' (Fin 7) where
  leafT := oc.leafT
  leafL := oc.leafL
  St0 := oc.St0
  Src := oc.Src
  leafJE p s := (oc.leafJE p s).map f
  leafDoE p s c := (oc.leafDoE p s c).map f
  leafDlE p s c := (oc.leafDlE p s c).map f
  measE p k c := (oc.measE p k c).map f
  freshE p k s c := (oc.freshE p k s c).map f
  rejE p k := (oc.rejE p k).map f
  R := oc.R
  St0c := oc.St0c

lemma anyEv_map (ev : ι' → Finset (Finset S)) (f : ι ↪ ι') (E : Finset ι) :
    anyEv ev (E.map f) = anyEv (ev ∘ f) E := by
  ext F; simp [mem_anyEv]

/-- **the physical realization does not change**, with the bad events pulled back by `f` -/
theorem ph_mapE (oc : OConeR S ι (Fin 7)) (f : ι ↪ ι') (ev : ι' → Finset (Finset S)) :
    (oc.mapE f).toOCone.ph ev = oc.toOCone.ph (ev ∘ f) := by
  simp only [OCone.ph, OConeR.mapE, anyEv_map]

end Map

end FactoryOuter

#print axioms FactoryOuter.ok2_zero2T
#print axioms FactoryOuter.ok2_plus2T
#print axioms FactoryOuter.OCtx.stat_sub_last
#print axioms FactoryOuter.OCtx.leaf_junk_sub
#print axioms FactoryOuter.OCtx.leaf_last_sub
#print axioms FactoryOuter.OCtx.meas_sub
#print axioms FactoryOuter.OCtx.fresh_sub
#print axioms FactoryOuter.OCtx.rej_sub
#print axioms FactoryOuter.ph_mapE

end FTQC
