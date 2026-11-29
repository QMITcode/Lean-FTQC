/-
Stage 11S, part 5: machine-checked shapes of the factory's inner events.

For every event of an outer tree, under the injectivity hypothesis: the number of locations per
inner coordinate `(Loc1 t e i).card`, and the numbers of |+> and |0> readings of `anc1 t e` (all
in the event's sector, pairwise distinct: `FactoryOuterSHyp`).

* Leaf events (`leaf_ev_shape`): `shapeL kind2 k` of stage 11A (whose values are `leaf_shapes`).
* Step events (`step_ev_shape`): `stepShape x l r j`, for a node of any `K` with any subtrees;
  a leaf input contributes X: 3 locations, 1 |+>, 1 |0>; Z: 2, 0, 1; a node input with `K'`
  attempts X: `3K'`, `K'`, `K'`; Z: `2K'`, 0, `K'` (`nS`, `nP`, `nZ`).
* `stepShape_table`: the six step kinds in closed form; `zero2T_shapes`, `plus2T_shapes`: the
  rows of the two trees of the instance.
-/
import Mathlib
import FTQC.Factory.FactoryOuterGood
import FTQC.Factory.FactoryOuterSLoc
import FTQC.Factory.FactoryOuterSCone
import FTQC.Factory.FactoryOuterSHyp

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-- class of an outer location -/
def OLoc.cl : OLoc → ℕ × Bool
  | .leaf _ κ _ => κ
  | .step _ _ κ _ _ => κ

/-- attempt of an outer location (0 at a leaf) -/
def OLoc.att : OLoc → ℕ
  | .leaf _ _ _ => 0
  | .step _ a _ _ _ => a

/-- number of locations per coordinate of the latest-step cone of a delivered block in sector
`s` -/
def nS : T2T → Bool → ℕ
  | .leaf _ _, s => if s then 2 else 3
  | .node _ np _ _, s => np.K * (if s then 2 else 3)

/-- number of |+> readings of that cone -/
def nP : T2T → Bool → ℕ
  | .leaf _ _, s => if s then 0 else 1
  | .node _ np _ _, s => if s then 0 else np.K

/-- number of |0> readings of that cone -/
def nZ : T2T → Bool → ℕ
  | .leaf _ _, _ => 1
  | .node _ np _ _, _ => np.K

/-- **the shape of step event `j` of a check of sector `x` with survivor input `l` and partner
input `r`**: (locations per coordinate, |+> readings, |0> readings) -/
def stepShape (x : Bool) (l r : T2T) (j : ℕ) : ℕ × ℕ × ℕ :=
  let K := ecOf (stepProg x) j
  let ch : ℕ × Bool → T2T := fun q => if q.1 = 0 then l else r
  (K.cls.length + (K.k2.map fun q => nS (ch q) q.2).sum,
   (K.slots.filter fun q => decide (q.1 = 4)).length + (K.k2.map fun q => nP (ch q) q.2).sum,
   (K.slots.filter fun q => !decide (q.1 = 4)).length + (K.k2.map fun q => nZ (ch q) q.2).sum)

/-! ## 1. Generic counting -/

lemma card_map_toFinset {α β : Type*} [DecidableEq β] {L : List α} (hL : L.Nodup) {f : α → β}
    (hf : Function.Injective f) : (L.map f).toFinset.card = L.length := by
  rw [List.toFinset_card_of_nodup (hL.map hf), List.length_map]

theorem statL_card (kind2 : Bool) (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) (i : Fin 7) :
    (statL kind2 t' q c s i).card = nS t' s := by
  cases t' with
  | leaf pi mu =>
    simp only [statL, nS]
    have hf : Function.Injective fun κ => OLoc.leaf q κ i := fun κ κ' h => congrArg OLoc.cl h
    cases s
    · rw [card_map_toFinset _ hf, (leaf_last kind2 c).1]
      · rfl
      · rw [(leaf_last kind2 c).1]; simp [r2_ne]
    · rw [card_map_toFinset _ hf, (leaf_last kind2 c).2]
      · rfl
      · rw [(leaf_last kind2 c).2]; simp
  | node x np l r =>
    simp only [statL, nS]
    rw [Finset.card_biUnion]
    · have hc : ∀ k, ((cones (stepProg x) 6 false s).cls.map fun κ => OLoc.step q k κ c i).toFinset.card =
          if s then 2 else 3 := by
        intro k
        have hf : Function.Injective fun κ => OLoc.step q k κ c i := fun κ κ' h => congrArg OLoc.cl h
        cases s
        · rw [card_map_toFinset _ hf, (step_last x).1]
          · rfl
          · rw [(step_last x).1]; simp
        · rw [card_map_toFinset _ hf, (step_last x).2]
          · rfl
          · rw [(step_last x).2]; simp
      simp only [hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro k _ k' _ hkk
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro o h1 h2
      simp only [List.mem_toFinset, List.mem_map] at h1 h2
      obtain ⟨κ, -, rfl⟩ := h1
      obtain ⟨κ', -, h⟩ := h2
      exact hkk (congrArg OLoc.att h).symm

theorem statR_plus (kind2 : Bool) (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) :
    ((statR kind2 t' q c s).filter fun a => kindO kind2 a.1).length = nP t' s := by
  cases t' with
  | leaf pi mu =>
    cases s
    · simp [statR, nP, (leaf_last kind2 c).1, kindO, prog_r2, opKind]
    · simp [statR, nP, (leaf_last kind2 c).2, kindO, prog_r2, opKind]
  | node x np l r =>
    simp only [statR, nP]
    rw [← List.countP_eq_length_filter, List.countP_flatMap]
    cases s
    · simp [(step_last x).1, kindO, Function.comp_def, List.countP_cons, List.map_const', List.sum_replicate]
    · simp [(step_last x).2, kindO, Function.comp_def, List.countP_cons, List.map_const', List.sum_replicate]

theorem statR_zero (kind2 : Bool) (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) :
    ((statR kind2 t' q c s).filter fun a => !kindO kind2 a.1).length = nZ t' s := by
  cases t' with
  | leaf pi mu =>
    cases s
    · simp [statR, nZ, (leaf_last kind2 c).1, kindO, prog_r2, opKind]
    · simp [statR, nZ, (leaf_last kind2 c).2, kindO, prog_r2, opKind]
  | node x np l r =>
    simp only [statR, nZ]
    rw [← List.countP_eq_length_filter, List.countP_flatMap]
    cases s
    · simp [(step_last x).1, kindO, Function.comp_def, List.countP_cons, List.map_const', List.sum_replicate]
    · simp [(step_last x).2, kindO, Function.comp_def, List.countP_cons, List.map_const', List.sum_replicate]

lemma k2L_pos {kind2 : Bool} {l r : T2T} {p : TPos} {a : ℕ} {c i : Fin 7} {q : ℕ × Bool}
    (hq : q.1 = 0 ∨ q.1 = 1) {o : OLoc} (ho : o ∈ k2L kind2 l r p a c i q) :
    o.pos = (decide (q.1 = 1), a) :: p := by
  unfold k2L at ho
  rcases hq with h | h
  · rw [if_pos h] at ho
    rw [(statL_mem ho).2.2.2, h]; rfl
  · rw [if_neg (by omega), if_pos h] at ho
    rw [(statL_mem ho).2.2.2, h]; rfl

lemma k2L_card (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c i : Fin 7) {q : ℕ × Bool}
    (hq : q.1 = 0 ∨ q.1 = 1) :
    (k2L kind2 l r p a c i q).card = nS (if q.1 = 0 then l else r) q.2 := by
  unfold k2L
  rcases hq with h | h
  · rw [if_pos h, if_pos h, statL_card]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), statL_card]

/-- the locations of a step event per coordinate (symbolic count) -/
theorem eL_step_card {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)}
    {l r : T2T} (hp : subAtG t p = some (.node x np l r)) (a : ℕ) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c i : Fin 7) :
    (eL kind2 t (.step p a j c) i).card = (stepShape x l r j).1 := by
  have hS := step_ev_struct' x hj
  rw [eL_node hp]
  have hf : Function.Injective fun κ => OLoc.step p a κ c i := fun κ κ' h => congrArg OLoc.cl h
  rw [Finset.card_union_of_disjoint, card_map_toFinset hS.2.2.2.2.2 hf, Finset.card_biUnion,
    List.sum_toFinset _ hS.2.2.2.2.1]
  · simp only [stepShape]
    congr 1
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact k2L_card kind2 l r p a c i (hS.2.2.1 q hq).1
  · intro q hq q' hq' hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro o h1 h2
    have hq1 := hS.2.2.1 q (List.mem_toFinset.mp hq)
    have hq1' := hS.2.2.1 q' (List.mem_toFinset.mp hq')
    have e2 := (k2L_pos hq1'.1 h2)
    rw [k2L_pos hq1.1 h1] at e2
    have hd : decide (q.1 = 1) = decide (q'.1 = 1) := congrArg Prod.fst (List.cons.inj e2).1
    have h12 : q.1 = q'.1 := by
      rcases hq1.1 with h | h <;> rcases hq1'.1 with h' | h' <;> simp_all
    exact hne (Prod.ext h12 (hq1.2.trans hq1'.2.symm))
  · rw [Finset.disjoint_left]
    intro o h1 h2
    simp only [List.mem_toFinset, List.mem_map] at h1
    obtain ⟨κ, -, rfl⟩ := h1
    obtain ⟨q, hq, h2⟩ := Finset.mem_biUnion.mp h2
    have := k2L_pos (hS.2.2.1 q (List.mem_toFinset.mp hq)).1 h2
    exact List.cons_ne_self _ _ this.symm

lemma k2R_plus (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c : Fin 7) {q : ℕ × Bool}
    (hq : q.1 = 0 ∨ q.1 = 1) :
    ((k2R kind2 l r p a c q).filter fun b => kindO kind2 b.1).length =
      nP (if q.1 = 0 then l else r) q.2 := by
  unfold k2R
  rcases hq with h | h
  · rw [if_pos h, if_pos h, statR_plus]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), statR_plus]

lemma k2R_zero (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c : Fin 7) {q : ℕ × Bool}
    (hq : q.1 = 0 ∨ q.1 = 1) :
    ((k2R kind2 l r p a c q).filter fun b => !kindO kind2 b.1).length =
      nZ (if q.1 = 0 then l else r) q.2 := by
  unfold k2R
  rcases hq with h | h
  · rw [if_pos h, if_pos h, statR_zero]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), statR_zero]

theorem eA_step_plus {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)}
    {l r : T2T} (hp : subAtG t p = some (.node x np l r)) (a : ℕ) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) :
    ((eA kind2 t (.step p a j c)).filter fun b => kindO kind2 b.1).length = (stepShape x l r j).2.1 := by
  have hS := step_ev_struct' x hj
  rw [eA_node hp, ← List.countP_eq_length_filter, List.countP_append, List.countP_map,
    List.countP_flatMap]
  simp only [stepShape]
  congr 1
  · rw [List.countP_eq_length_filter]; rfl
  · congr 1
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp_apply, List.countP_eq_length_filter]
    exact k2R_plus kind2 l r p a c (hS.2.2.1 q hq).1

theorem eA_step_zero {kind2 : Bool} {t : T2T} {p : TPos} {x : Bool} {np : ParamsG (Fin 7)}
    {l r : T2T} (hp : subAtG t p = some (.node x np l r)) (a : ℕ) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) :
    ((eA kind2 t (.step p a j c)).filter fun b => !kindO kind2 b.1).length =
      (stepShape x l r j).2.2 := by
  have hS := step_ev_struct' x hj
  rw [eA_node hp, ← List.countP_eq_length_filter, List.countP_append, List.countP_map,
    List.countP_flatMap]
  simp only [stepShape]
  congr 1
  · rw [List.countP_eq_length_filter]; rfl
  · congr 1
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp_apply, List.countP_eq_length_filter]
    exact k2R_zero kind2 l r p a c (hS.2.2.1 q hq).1

/-! ## 2. The shapes of the events, under injectivity -/

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] {X : OCtx S} {t : T2T}

lemma Loc1_card (hinj : X.InjT t) {e : OEv} (he : e ∈ oEvs t []) (i : Fin 7) :
    (X.Loc1 t e i).card = (eL X.kind2 t e i).card := by
  rw [X.Loc1_eq]
  refine Finset.card_image_of_injOn fun o ho o' ho' h => ?_
  exact embO_injOn hinj (Finset.mem_coe.mpr ((oEv_mem (kind2 := X.kind2) he).1 i o ho).1)
    (Finset.mem_coe.mpr ((oEv_mem (kind2 := X.kind2) he).1 i o' ho').1) h

/-- **shape of a leaf event**: `shapeL` of stage 11A (values: `leaf_shapes`) -/
theorem leaf_ev_shape (hinj : X.InjT t) {p : TPos} {pi : Bool → ℝ}
    {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ} (hp : subAtG t p = some (.leaf pi mu))
    {k : ℕ} (h1 : 26 ≤ k) (h2 : k < 54) (i : Fin 7) :
    (X.Loc1 t (.leaf p k) i).card = (shapeL X.kind2 k).1 ∧
    ((X.anc1 t (.leaf p k)).filter fun a => X.kA a.1).length = (shapeL X.kind2 k).2.1 ∧
    ((X.anc1 t (.leaf p k)).filter fun a => !X.kA a.1).length = (shapeL X.kind2 k).2.2 := by
  have he : OEv.leaf p k ∈ oEvs t [] := oEvs_sub hp (by
    simp only [oEvs]; exact mem_leafEvs.mpr ⟨k, h1, h2, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [Loc1_card hinj he]
    simp only [eL, shapeL]
    have hf : Function.Injective fun κ => OLoc.leaf p κ i := fun κ κ' h => congrArg OLoc.cl h
    rw [card_map_toFinset (leaf_ev_struct' X.kind2 h1 h2).2.2.2 hf,
      List.toFinset_card_of_nodup (leaf_ev_struct' X.kind2 h1 h2).2.2.2]
  · rw [X.anc1_eq]
    simp only [eA, shapeL, List.filter_map, List.length_map]
    rfl
  · rw [X.anc1_eq]
    simp only [eA, shapeL, List.filter_map, List.length_map]
    rfl

/-- **shape of a step event** (op `j ∈ {3, 4, 5}` of attempt `a < K` of the node `(x, l, r)` at
`p`, any column and coordinate) -/
theorem step_ev_shape (hinj : X.InjT t) {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c i : Fin 7) :
    (X.Loc1 t (.step p a j c) i).card = (stepShape x l r j).1 ∧
    ((X.anc1 t (.step p a j c)).filter fun b => X.kA b.1).length = (stepShape x l r j).2.1 ∧
    ((X.anc1 t (.step p a j c)).filter fun b => !X.kA b.1).length = (stepShape x l r j).2.2 := by
  have he : OEv.step p a j c ∈ oEvs t [] := oEvs_sub hp (by
    simp only [oEvs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    exact ⟨a, ha, Or.inr (mem_stepEvs.mpr ⟨j, c, hj, rfl⟩)⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [Loc1_card hinj he, eL_step_card hp a hj c i]
  · rw [X.anc1_eq]; exact eA_step_plus hp a hj c
  · rw [X.anc1_eq]; exact eA_step_zero hp a hj c

end OCtx

/-! ## 3. The table -/

/-- **the six step kinds** -/
theorem stepShape_table (l r : T2T) :
    stepShape false l r 3 = (2 + nS r false + nS l false, nP r false + nP l false,
      nZ r false + nZ l false) ∧
    stepShape false l r 4 = (3 + nS l false, 1 + nP l false, nZ l false) ∧
    stepShape false l r 5 = (4 + (nS l true + nS r true), 1 + (nP l true + nP r true),
      1 + (nZ l true + nZ r true)) ∧
    stepShape true l r 3 = (2 + nS r true + nS l true, nP r true + nP l true,
      nZ r true + nZ l true) ∧
    stepShape true l r 4 = (3 + (nS l false + nS r false), 1 + (nP l false + nP r false),
      nZ l false + nZ r false) ∧
    stepShape true l r 5 = (4 + nS l true, 1 + nP l true, 1 + nZ l true) := by
  have hc := step_cones
  simp only [stepShape, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  simp [add_assoc]

/-- a lower node (any `K`, leaf inputs) -/
theorem lower_shapes (x : Bool) (pi pi' : Bool → ℝ)
    (mu mu' : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ) :
    let l := TTreeG.leaf pi mu
    let r := TTreeG.leaf pi' mu'
    (stepShape false l r 3, stepShape false l r 4, stepShape false l r 5) =
      ((8, 2, 2), (6, 2, 1), (8, 1, 3)) ∧
    (stepShape true l r 3, stepShape true l r 4, stepShape true l r 5) =
      ((6, 0, 2), (9, 3, 2), (6, 1, 2)) := by
  have h := stepShape_table (TTreeG.leaf pi mu) (TTreeG.leaf pi' mu')
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, nS, nP, nZ]
  simp

/-- a root node checking sector `x` whose two inputs are nodes with `K₁`, `K₂` attempts -/
theorem root_shapes (x y y' : Bool) (np np₁ np₂ : ParamsG (Fin 7)) (l₁ r₁ l₂ r₂ : T2T) :
    let l := TTreeG.node y np₁ l₁ r₁
    let r := TTreeG.node y' np₂ l₂ r₂
    (stepShape false l r 3, stepShape false l r 4, stepShape false l r 5) =
      ((2 + 3 * np₂.K + 3 * np₁.K, np₂.K + np₁.K, np₂.K + np₁.K),
       (3 + 3 * np₁.K, 1 + np₁.K, np₁.K),
       (4 + (2 * np₁.K + 2 * np₂.K), 1, 1 + (np₁.K + np₂.K))) ∧
    (stepShape true l r 3, stepShape true l r 4, stepShape true l r 5) =
      ((2 + 2 * np₂.K + 2 * np₁.K, 0, np₂.K + np₁.K),
       (3 + (3 * np₁.K + 3 * np₂.K), 1 + (np₁.K + np₂.K), np₁.K + np₂.K),
       (4 + 2 * np₁.K, 1, 1 + np₁.K)) := by
  have h := stepShape_table (TTreeG.node y np₁ l₁ r₁) (TTreeG.node y' np₂ l₂ r₂)
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, nS, nP, nZ]
  simp [mul_comm]

/-- **the rows of `zero2T`** (root checks Z, lower nodes check X, `K = 3` everywhere) -/
theorem zero2T_shapes :
    ∃ l r, Steane.zero2T = .node true (Steane.np2 true 3) l r ∧
      (stepShape true l r 3, stepShape true l r 4, stepShape true l r 5) =
        ((14, 0, 6), (21, 7, 6), (10, 1, 4)) ∧
      ∃ ll lr, l = .node false (Steane.np2 false 4) ll lr ∧ r = .node false (Steane.np2 false 4) ll lr ∧
        (stepShape false ll lr 3, stepShape false ll lr 4, stepShape false ll lr 5) =
          ((8, 2, 2), (6, 2, 1), (8, 1, 3)) := by
  refine ⟨_, _, rfl, ?_, _, _, rfl, rfl, ?_⟩
  · have h := (root_shapes true false false (Steane.np2 true 3) (Steane.np2 false 4)
      (Steane.np2 false 4) (Steane.leaf2 Steane.rawZero) (Steane.leaf2 Steane.rawZero)
      (Steane.leaf2 Steane.rawZero) (Steane.leaf2 Steane.rawZero)).2
    simp only [Steane.np2] at h
    exact h
  · exact (lower_shapes false _ _ _ _).1

/-- **the rows of `plus2T`** (root checks X, lower nodes check Z, `K = 3` everywhere) -/
theorem plus2T_shapes :
    ∃ l r, Steane.plus2T = .node false (Steane.np2 false 3) l r ∧
      (stepShape false l r 3, stepShape false l r 4, stepShape false l r 5) =
        ((20, 6, 6), (12, 4, 3), (16, 1, 7)) ∧
      ∃ ll lr, l = .node true (Steane.np2 true 4) ll lr ∧ r = .node true (Steane.np2 true 4) ll lr ∧
        (stepShape true ll lr 3, stepShape true ll lr 4, stepShape true ll lr 5) =
          ((6, 0, 2), (9, 3, 2), (6, 1, 2)) := by
  refine ⟨_, _, rfl, ?_, _, _, rfl, rfl, ?_⟩
  · have h := (root_shapes false true true (Steane.np2 false 3) (Steane.np2 true 4)
      (Steane.np2 true 4) (Steane.leaf2 Steane.rawPlus) (Steane.leaf2 Steane.rawPlus)
      (Steane.leaf2 Steane.rawPlus) (Steane.leaf2 Steane.rawPlus)).1
    simp only [Steane.np2] at h
    exact h
  · exact (lower_shapes true _ _ _ _).2

end FactoryOuter

#print axioms FactoryOuter.statL_card
#print axioms FactoryOuter.eL_step_card
#print axioms FactoryOuter.OCtx.leaf_ev_shape
#print axioms FactoryOuter.OCtx.step_ev_shape
#print axioms FactoryOuter.stepShape_table
#print axioms FactoryOuter.zero2T_shapes
#print axioms FactoryOuter.plus2T_shapes

end FTQC
