/-
Stage 11S, part 2: symbolic (embedding-free) closed forms of the latest-step cones `stat` and of
the event cones `Loc1`, `anc1` of stage 11A, and the membership facts every disjointness and
cardinality proof uses.

* `statL`, `statR`: the latest-step cone of the block delivered by `t'` at `q`, as outer
  locations and readings; `stat_L`, `stat_R`: `stat` is their image under `embO`.
* `eL`, `eA`: the cone of an inner event; `Loc1_eq`, `anc1_eq`.
* `statL_mem`, `statR_mem`, `leafEv_mem`, `stepEv_mem`: every location of the cone of an event of
  the tree is an outer location of the tree, at the event's coordinate, and (second-round leaf
  events and step events) at the event's column; every reading is a reading of the tree, in the
  event's sector (and column).
-/
import Mathlib
import FTQC.Factory.FactoryOuterGood
import FTQC.Factory.FactoryOuterSLoc

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-! ## 1. Symbolic closed forms -/

/-- latest-step cone (locations) of the block delivered by `t'` at `q`, column `c`, sector `s`,
coordinate `i` -/
def statL (kind2 : Bool) : T2T → TPos → Fin 7 → Bool → Fin 7 → Finset OLoc
  | .leaf _ _, q, c, s, i => ((cones (leafProg kind2) 54 c s).cls.map fun κ => OLoc.leaf q κ i).toFinset
  | .node x np _ _, q, c, s, i => (range np.K).biUnion fun k =>
      ((cones (stepProg x) 6 false s).cls.map fun κ => OLoc.step q k κ c i).toFinset

/-- latest-step cone (readings) -/
def statR (kind2 : Bool) : T2T → TPos → Fin 7 → Bool → List (ORd × Bool)
  | .leaf _ _, q, c, s => (cones (leafProg kind2) 54 c s).slots.map fun κ => (ORd.leaf q κ.1, κ.2)
  | .node x np _ _, q, c, s => (List.range np.K).flatMap fun k =>
      (cones (stepProg x) 6 false s).slots.map fun κ => (ORd.step q k κ.1 c, κ.2)

/-- the outer-reading part of a step cone (locations) -/
def k2L (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c i : Fin 7) (q : ℕ × Bool) : Finset OLoc :=
  if q.1 = 0 then statL kind2 l ((false, a) :: p) c q.2 i
  else if q.1 = 1 then statL kind2 r ((true, a) :: p) c q.2 i else ∅

/-- the outer-reading part of a step cone (readings) -/
def k2R (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c : Fin 7) (q : ℕ × Bool) :
    List (ORd × Bool) :=
  if q.1 = 0 then statR kind2 l ((false, a) :: p) c q.2
  else if q.1 = 1 then statR kind2 r ((true, a) :: p) c q.2 else []

/-- **symbolic locations of the cone of an event** -/
def eL (kind2 : Bool) (t : T2T) : OEv → Fin 7 → Finset OLoc
  | .leaf p k, i => ((ecOf (leafProg kind2) k).cls.map fun κ => OLoc.leaf p κ i).toFinset
  | .step p a k c, i => match subAtG t p with
    | some (.node x _ l r) =>
        ((ecOf (stepProg x) k).cls.map fun κ => OLoc.step p a κ c i).toFinset ∪
          (ecOf (stepProg x) k).k2.toFinset.biUnion (k2L kind2 l r p a c i)
    | _ => ∅

/-- **readings of the cone of an event** -/
def eA (kind2 : Bool) (t : T2T) : OEv → List (ORd × Bool)
  | .leaf p k => (ecOf (leafProg kind2) k).slots.map fun q => (ORd.leaf p q.1, q.2)
  | .step p a k c => match subAtG t p with
    | some (.node x _ l r) =>
        (ecOf (stepProg x) k).slots.map (fun q => (ORd.step p a q.1 c, q.2)) ++
          (ecOf (stepProg x) k).k2.flatMap (k2R kind2 l r p a c)
    | _ => []

lemma eL_node {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (h : subAtG t p = some (.node x np l r)) (a k : ℕ) (c i : Fin 7) :
    eL kind2 t (.step p a k c) i =
      ((ecOf (stepProg x) k).cls.map fun κ => OLoc.step p a κ c i).toFinset ∪
        (ecOf (stepProg x) k).k2.toFinset.biUnion (k2L kind2 l r p a c i) := by
  simp only [eL, h]

lemma eA_node {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (h : subAtG t p = some (.node x np l r)) (a k : ℕ) (c : Fin 7) :
    eA kind2 t (.step p a k c) =
      (ecOf (stepProg x) k).slots.map (fun q => (ORd.step p a q.1 c, q.2)) ++
        (ecOf (stepProg x) k).k2.flatMap (k2R kind2 l r p a c) := by
  simp only [eA, h]

/-! ## 2. The closed forms are the cones of stage 11A -/

lemma img_toFinset_map {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (L : List α) (f : α → β)
    (g : β → γ) : (L.map f).toFinset.image g = (L.map fun a => g (f a)).toFinset := by
  ext y
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

lemma biUnion_empty' {α β : Type*} [DecidableEq β] (s : Finset α) :
    s.biUnion (fun _ => (∅ : Finset β)) = ∅ := by
  ext; simp

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

lemma k2_last (x s : Bool) : (cones (stepProg x) 6 false s).k2 = [] := by
  cases s
  · rw [(step_last x).1]
  · rw [(step_last x).2]

theorem stat_L (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) (i : Fin 7) :
    (X.stat t' q).1 c s i = (statL X.kind2 t' q c s i).image X.embO := by
  cases t' with
  | leaf pi mu =>
    simp only [stat, statL, Model.Lc, leafM, img_toFinset_map, biUnion_empty', Finset.union_empty]
  | node x np l r =>
    simp only [stat, statL]
    rw [Finset.biUnion_image]
    congr 1
    funext k
    simp only [Model.Lc, stepM, k2_last, img_toFinset_map, List.toFinset_nil,
      Finset.biUnion_empty, Finset.union_empty]

theorem stat_R (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) :
    (X.stat t' q).2 c s = statR X.kind2 t' q c s := by
  cases t' with
  | leaf pi mu =>
    simp [stat, statR, Model.Ac, leafM]
  | node x np l r =>
    simp only [stat, statR]
    congr 1
    funext k
    simp [Model.Ac, stepM, k2_last]

theorem Loc1_eq (t : T2T) (e : OEv) (i : Fin 7) :
    X.Loc1 t e i = (eL X.kind2 t e i).image X.embO := by
  cases e with
  | leaf p k =>
    simp only [Loc1, eL, Model.Lc, leafM, img_toFinset_map, biUnion_empty', Finset.union_empty]
  | step p a k c =>
    rcases h : subAtG t p with _ | t'
    · simp [Loc1, eL, h]
    · cases t' with
      | leaf pi mu => simp [Loc1, eL, h]
      | node x np l r =>
        simp only [Loc1, eL, h, Model.Lc, Finset.image_union, Finset.biUnion_image]
        congr 1
        · simp only [img_toFinset_map, stepM]
        · congr 1
          funext q
          simp only [stepM, k2L]
          split_ifs
          · exact X.stat_L _ _ _ _ _
          · exact X.stat_L _ _ _ _ _
          · simp

theorem anc1_eq (t : T2T) (e : OEv) : X.anc1 t e = eA X.kind2 t e := by
  cases e with
  | leaf p k =>
    simp [anc1, eA, Model.Ac, leafM]
  | step p a k c =>
    rcases h : subAtG t p with _ | t'
    · simp [anc1, eA, h]
    · cases t' with
      | leaf pi mu => simp [anc1, eA, h]
      | node x np l r =>
        simp only [anc1, eA, h, Model.Ac]
        congr 1
        refine List.flatMap_congr fun q _ => ?_
        simp only [stepM, k2R]
        split_ifs
        · exact X.stat_R _ _ _ _
        · exact X.stat_R _ _ _ _
        · rfl

lemma regO_eq (t : T2T) (e : OEv) : X.regO t e =
    univ.biUnion (fun i => (eL X.kind2 t e i).image X.embO) ∪
      (eA X.kind2 t e).toFinset.biUnion (R1f X.kA X.embA X.adv) := by
  unfold regO
  rw [X.anc1_eq]
  congr 1
  exact Finset.biUnion_congr rfl fun i _ => X.Loc1_eq t e i

end OCtx

/-! ## 3. Finite facts on the cones of the two programs -/

theorem r2_range (s : Bool) (c : Fin 7) : 26 ≤ r2 s c ∧ r2 s c < 54 := by
  unfold r2; cases s <;> simp <;> omega

theorem r2_ne (c : Fin 7) : r2 false c ≠ r2 true c := by
  unfold r2; simp

lemma leaf_last_cls (kind2 : Bool) (c : Fin 7) (s : Bool) :
    (∀ κ ∈ (cones (leafProg kind2) 54 c s).cls, κ.1 = r2 false c ∨ κ.1 = r2 true c) ∧
    (∀ q ∈ (cones (leafProg kind2) 54 c s).slots, (q.1 = r2 false c ∨ q.1 = r2 true c) ∧ q.2 = s) := by
  cases s
  · rw [(leaf_last kind2 c).1]
    refine ⟨fun κ hκ => ?_, fun q hq => ?_⟩
    · simp at hκ; rcases hκ with rfl | rfl | rfl <;> simp
    · simp at hq; rcases hq with rfl | rfl <;> simp
  · rw [(leaf_last kind2 c).2]
    refine ⟨fun κ hκ => ?_, fun q hq => ?_⟩
    · simp at hκ; rcases hκ with rfl | rfl <;> simp
    · simp at hq; subst hq; simp

lemma step_last_cls (x s : Bool) :
    (∀ κ ∈ (cones (stepProg x) 6 false s).cls, κ ∈ stepCls) ∧
    (∀ q ∈ (cones (stepProg x) 6 false s).slots, (q.1 = 4 ∨ q.1 = 5) ∧ q.2 = s) := by
  cases s
  · rw [(step_last x).1]
    refine ⟨fun κ hκ => ?_, fun q hq => ?_⟩
    · simp at hκ; rcases hκ with rfl | rfl | rfl <;> simp [stepCls]
    · simp at hq; rcases hq with rfl | rfl <;> simp
  · rw [(step_last x).2]
    refine ⟨fun κ hκ => ?_, fun q hq => ?_⟩
    · simp at hκ; rcases hκ with rfl | rfl <;> simp [stepCls]
    · simp at hq; subst hq; simp

/-- sector of the leaf EC op `26 + j` -/
def lsec (j : ℕ) : Bool := decide (j / 7 % 2 = 1)

/-- **the leaf event cones** (all 28 EC events, both kinds): classes of ops `< 54`, readings of
NEW or EC ops, all in the event's sector, no reading twice, no outer-reading part -/
theorem leaf_ev_struct : ∀ (kind2 : Bool) (j : Fin 28),
    (∀ κ ∈ (ecOf (leafProg kind2) (26 + j.val)).cls, κ.1 < 54) ∧
    (∀ q ∈ (ecOf (leafProg kind2) (26 + j.val)).slots,
      (q.1 < 7 ∨ (26 ≤ q.1 ∧ q.1 < 54)) ∧ q.2 = lsec j.val) ∧
    (ecOf (leafProg kind2) (26 + j.val)).slots.Nodup ∧
    (ecOf (leafProg kind2) (26 + j.val)).cls.Nodup := by
  decide +kernel

/-- **the second-round leaf event cones are column-local**: every class and every reading of
the cone of the second-round EC of block `b` belongs to an EC op of block `b` -/
theorem leaf_r2_col : ∀ (kind2 s : Bool) (b : Fin 7),
    (∀ κ ∈ (ecOf (leafProg kind2) (r2 s b)).cls, kcol κ.1 = some b) ∧
    (∀ q ∈ (ecOf (leafProg kind2) (r2 s b)).slots, kcol q.1 = some b) := by
  decide +kernel

/-- sector of step op `j` of a check of sector `x` (3: `x`, 4: X, 5: Z) -/
def jsec (x : Bool) (j : ℕ) : Bool := if j = 3 then x else decide (j = 5)

/-- **the step event cones**: classes among the step classes, own readings of ops 4, 5,
outer-reading parts of the two inputs, all in the event's sector, without repetitions -/
theorem step_ev_struct : ∀ (x : Bool) (j : Fin 3),
    (∀ κ ∈ (ecOf (stepProg x) (j.val + 3)).cls, κ ∈ stepCls) ∧
    (∀ q ∈ (ecOf (stepProg x) (j.val + 3)).slots, (q.1 = 4 ∨ q.1 = 5) ∧ q.2 = jsec x (j.val + 3)) ∧
    (∀ q ∈ (ecOf (stepProg x) (j.val + 3)).k2, (q.1 = 0 ∨ q.1 = 1) ∧ q.2 = jsec x (j.val + 3)) ∧
    (ecOf (stepProg x) (j.val + 3)).slots.Nodup ∧ (ecOf (stepProg x) (j.val + 3)).k2.Nodup ∧
    (ecOf (stepProg x) (j.val + 3)).cls.Nodup := by
  decide

lemma step_ev_struct' (x : Bool) {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 5) :
    (∀ κ ∈ (ecOf (stepProg x) j).cls, κ ∈ stepCls) ∧
    (∀ q ∈ (ecOf (stepProg x) j).slots, (q.1 = 4 ∨ q.1 = 5) ∧ q.2 = jsec x j) ∧
    (∀ q ∈ (ecOf (stepProg x) j).k2, (q.1 = 0 ∨ q.1 = 1) ∧ q.2 = jsec x j) ∧
    (ecOf (stepProg x) j).slots.Nodup ∧ (ecOf (stepProg x) j).k2.Nodup ∧
    (ecOf (stepProg x) j).cls.Nodup := by
  rcases hj with rfl | rfl | rfl
  · exact step_ev_struct x 0
  · exact step_ev_struct x 1
  · exact step_ev_struct x 2

lemma leaf_ev_struct' (kind2 : Bool) {k : ℕ} (h1 : 26 ≤ k) (h2 : k < 54) :
    (∀ κ ∈ (ecOf (leafProg kind2) k).cls, κ.1 < 54) ∧
    (∀ q ∈ (ecOf (leafProg kind2) k).slots,
      (q.1 < 7 ∨ (26 ≤ q.1 ∧ q.1 < 54)) ∧ q.2 = lsec (k - 26)) ∧
    (ecOf (leafProg kind2) k).slots.Nodup ∧ (ecOf (leafProg kind2) k).cls.Nodup := by
  have := leaf_ev_struct kind2 ⟨k - 26, by omega⟩
  simp only [show 26 + (k - 26) = k by omega] at this
  exact this

/-! ## 4. Membership -/

/-- every location of a latest-step cone is an outer location of the subtree, at the column
and coordinate, at the subtree's position -/
theorem statL_mem {kind2 : Bool} {t' : T2T} {q : TPos} {c : Fin 7} {s : Bool} {i : Fin 7} {o : OLoc}
    (h : o ∈ statL kind2 t' q c s i) :
    o ∈ oLocs t' q ∧ o.col = some c ∧ o.coord = i ∧ o.pos = q := by
  cases t' with
  | leaf pi mu =>
    simp only [statL, List.mem_toFinset, List.mem_map] at h
    obtain ⟨κ, hκ, rfl⟩ := h
    have h1 := (leaf_last_cls kind2 c s).1 κ hκ
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [oLocs]
      refine mem_leafOLocs.mpr ⟨κ, i, ?_, rfl⟩
      rcases h1 with h1 | h1 <;> rw [h1] <;> exact (r2_range _ _).2
    · show kcol κ.1 = some c
      rcases h1 with h1 | h1 <;> rw [h1, kcol_r2]
  | node x np l r =>
    simp only [statL, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset, List.mem_map] at h
    obtain ⟨k, hk, κ, hκ, rfl⟩ := h
    refine ⟨?_, rfl, rfl, rfl⟩
    simp only [oLocs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    exact ⟨k, hk, Or.inr (mem_stepOLocs.mpr ⟨κ, c, i, (step_last_cls x s).1 κ hκ, rfl⟩)⟩

/-- every reading of a latest-step cone is a reading of the subtree, at the column and sector,
at the subtree's position -/
theorem statR_mem {kind2 : Bool} {t' : T2T} {q : TPos} {c : Fin 7} {s : Bool} {a : ORd × Bool}
    (h : a ∈ statR kind2 t' q c s) :
    a.1 ∈ oRds t' q ∧ a.1.col = some c ∧ a.2 = s ∧ a.1.pos = q := by
  cases t' with
  | leaf pi mu =>
    simp only [statR, List.mem_map] at h
    obtain ⟨κ, hκ, rfl⟩ := h
    have h1 := (leaf_last_cls kind2 c s).2 κ hκ
    refine ⟨?_, ?_, h1.2, rfl⟩
    · simp only [oRds]
      refine mem_leafRds.mpr ⟨κ.1, Or.inr ?_, rfl⟩
      rcases h1.1 with h | h <;> rw [h] <;> exact r2_range _ _
    · show kcol κ.1 = some c
      rcases h1.1 with h | h <;> rw [h, kcol_r2]
  | node x np l r =>
    simp only [statR, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨k, hk, κ, hκ, rfl⟩ := h
    have h1 := (step_last_cls x s).2 κ hκ
    refine ⟨?_, rfl, h1.2, rfl⟩
    simp only [oRds, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    exact ⟨k, hk, Or.inr (mem_stepRds.mpr ⟨κ.1, c, h1.1, rfl⟩)⟩

/-- **leaf events**: locations of the leaf at the coordinate, readings of the leaf in the
event's sector -/
theorem leafEv_mem {kind2 : Bool} {t : T2T} {p : TPos} {pi : Bool → ℝ}
    {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ} (hp : subAtG t p = some (.leaf pi mu))
    {k : ℕ} (h1 : 26 ≤ k) (h2 : k < 54) :
    (∀ i, ∀ o ∈ eL kind2 t (.leaf p k) i, o ∈ oLocs t [] ∧ o.coord = i ∧ o.pos = p) ∧
    (∀ a ∈ eA kind2 t (.leaf p k), a.1 ∈ oRds t [] ∧ a.2 = lsec (k - 26) ∧ a.1.pos = p) := by
  have hS := leaf_ev_struct' kind2 h1 h2
  refine ⟨fun i o ho => ?_, fun a ha => ?_⟩
  · simp only [eL, List.mem_toFinset, List.mem_map] at ho
    obtain ⟨κ, hκ, rfl⟩ := ho
    exact ⟨leafOLocs_sub hp (mem_leafOLocs.mpr ⟨κ, i, hS.1 κ hκ, rfl⟩), rfl, rfl⟩
  · simp only [eA, List.mem_map] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    exact ⟨leafRds_sub hp (mem_leafRds.mpr ⟨q.1, (hS.2.1 q hq).1, rfl⟩), (hS.2.1 q hq).2, rfl⟩

/-- **second-round leaf events are at their block's column** -/
theorem leafEv_col (kind2 : Bool) (t : T2T) (p : TPos) (s : Bool) (b : Fin 7) :
    (∀ i, ∀ o ∈ eL kind2 t (.leaf p (r2 s b)) i, o.col = some b) ∧
    (∀ a ∈ eA kind2 t (.leaf p (r2 s b)), a.1.col = some b) := by
  have hC := leaf_r2_col kind2 s b
  refine ⟨fun i o ho => ?_, fun a ha => ?_⟩
  · simp only [eL, List.mem_toFinset, List.mem_map] at ho
    obtain ⟨κ, hκ, rfl⟩ := ho
    exact hC.1 κ hκ
  · simp only [eA, List.mem_map] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    exact hC.2 q hq

/-- **step events**: locations of the tree at the event's column and coordinate (own classes
at `p`, the inputs' latest-step cones below), readings of the tree at the event's column and
sector -/
theorem stepEv_mem {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)}
    {l r : T2T} (hp : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K)
    {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) :
    (∀ i, ∀ o ∈ eL kind2 t (.step p a j c) i, o ∈ oLocs t [] ∧ o.col = some c ∧ o.coord = i) ∧
    (∀ b ∈ eA kind2 t (.step p a j c), b.1 ∈ oRds t [] ∧ b.1.col = some c ∧ b.2 = jsec x j) := by
  have hS := step_ev_struct' x hj
  have hl : subAtG t ((false, a) :: p) = some l := by simpa using subAtG_child hp ha false
  have hr : subAtG t ((true, a) :: p) = some r := by simpa using subAtG_child hp ha true
  refine ⟨fun i o ho => ?_, fun b hb => ?_⟩
  · rw [eL_node hp] at ho
    rcases Finset.mem_union.mp ho with ho | ho
    · simp only [List.mem_toFinset, List.mem_map] at ho
      obtain ⟨κ, hκ, rfl⟩ := ho
      exact ⟨stepOLocs_sub hp ha (mem_stepOLocs.mpr ⟨κ, c, i, hS.1 κ hκ, rfl⟩), rfl, rfl⟩
    · obtain ⟨q, hq, ho⟩ := Finset.mem_biUnion.mp ho
      have hq' := hS.2.2.1 q (List.mem_toFinset.mp hq)
      unfold k2L at ho
      rcases hq'.1 with h0 | h0
      · rw [if_pos h0] at ho
        have := statL_mem ho
        exact ⟨oLocs_sub hl this.1, this.2.1, this.2.2.1⟩
      · rw [if_neg (by omega), if_pos h0] at ho
        have := statL_mem ho
        exact ⟨oLocs_sub hr this.1, this.2.1, this.2.2.1⟩
  · rw [eA_node hp] at hb
    rcases List.mem_append.mp hb with hb | hb
    · simp only [List.mem_map] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      exact ⟨stepRds_sub hp ha (mem_stepRds.mpr ⟨q.1, c, (hS.2.1 q hq).1, rfl⟩), rfl,
        (hS.2.1 q hq).2⟩
    · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
      have hq' := hS.2.2.1 q hq
      unfold k2R at hb
      rcases hq'.1 with h0 | h0
      · rw [if_pos h0] at hb
        have := statR_mem hb
        exact ⟨oRds_sub hl this.1, this.2.1, this.2.2.1.trans hq'.2⟩
      · rw [if_neg (by omega), if_pos h0] at hb
        have := statR_mem hb
        exact ⟨oRds_sub hr this.1, this.2.1, this.2.2.1.trans hq'.2⟩

/-- **every event of the tree**: locations of the tree at the coordinate, readings of the tree,
all in one sector -/
theorem oEv_mem {kind2 : Bool} {t : T2T} {e : OEv} (he : e ∈ oEvs t []) :
    (∀ i, ∀ o ∈ eL kind2 t e i, o ∈ oLocs t [] ∧ o.coord = i) ∧
    ∃ s, ∀ a ∈ eA kind2 t e, a.1 ∈ oRds t [] ∧ a.2 = s := by
  rcases mem_oEvs he with ⟨p, pi, mu, k, hp, h1, h2, rfl⟩ | ⟨p, x, np, l, r, a, j, c, hp, ha, hj, rfl⟩
  · have h := leafEv_mem (kind2 := kind2) hp h1 h2
    exact ⟨fun i o ho => ⟨(h.1 i o ho).1, (h.1 i o ho).2.1⟩,
      lsec (k - 26), fun b hb => ⟨(h.2 b hb).1, (h.2 b hb).2.1⟩⟩
  · have h := stepEv_mem (kind2 := kind2) hp ha hj c
    exact ⟨fun i o ho => ⟨(h.1 i o ho).1, (h.1 i o ho).2.2⟩,
      jsec x j, fun b hb => ⟨(h.2 b hb).1, (h.2 b hb).2.2⟩⟩

end FactoryOuter

#print axioms FactoryOuter.OCtx.stat_L
#print axioms FactoryOuter.OCtx.stat_R
#print axioms FactoryOuter.OCtx.Loc1_eq
#print axioms FactoryOuter.OCtx.anc1_eq
#print axioms FactoryOuter.leaf_ev_struct
#print axioms FactoryOuter.leaf_r2_col
#print axioms FactoryOuter.step_ev_struct
#print axioms FactoryOuter.stepEv_mem
#print axioms FactoryOuter.oEv_mem

end FTQC
