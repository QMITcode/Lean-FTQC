/-
Stage 11S, part 3: the structural fields of `GoodCR` for the outer trees and the address
condition `B_base`, from the one injectivity hypothesis `InjT`.

* `leaf_col_disj`: the old and last cones of distinct columns of a leaf are disjoint.
* `meas_St0c_disj`: a measurement cone of column `c` avoids `St0c p k c'` for `c' ≠ c`.
* `meas_col_disj`, `fresh_col_disj`: measurement and fresh cones of distinct columns are disjoint.
* `B_base`: distinct addresses have disjoint source sets.
* `goodCR_of_num`: with 11A's region inclusions and acceptance rule, `GoodCR (ocT t) ev (regO t) v t []`
  holds as soon as the purely numeric fields (`NumCR`) hold.
-/
import Mathlib
import FTQC.Factory.FactoryOuterGood
import FTQC.Factory.FactoryOuterSLoc
import FTQC.Factory.FactoryOuterSCone

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-- **The numeric fields of `GoodCR`** (everything else is proved below): leaf junk sum `≤ π`,
leaf column-moment product `≤ μ`, measurement column moment `≤ g_m`, fresh column moment
`≤ g_f`, rejection sum `≤ ρ_step`, at every leaf and every attempt of every node. -/
def NumCR {S ι C : Type*} [DecidableEq C] [Fintype C] (oc : OConeR S ι C) (v : ι → ℝ) :
    TTreeG C → TPos → Prop
  | .leaf pi mu, p => (∀ s, ∑ e ∈ oc.leafJE p s, v e ≤ pi s) ∧
      (∀ s, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
        colMu v (oc.leafDoE p s) A * colMu v (oc.leafDlE p s) A' ≤ mu s A A')
  | .node _ np l r, p => ∀ k < np.K,
      NumCR oc v l ((false, k) :: p) ∧ NumCR oc v r ((true, k) :: p) ∧
      (∀ A : Finset C, A.Nonempty → colMu v (oc.measE p k) A ≤ np.gm A) ∧
      (∀ s, ∀ A : Finset C, A.Nonempty → colMu v (oc.freshE p k s) A ≤ np.gf s A) ∧
      (∑ e ∈ oc.rejE p k, v e ≤ np.rhoStep)

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] {X : OCtx S} {t : T2T}

attribute [local irreducible] OCtx.rdsR OCtx.locsL R1f

/-! ## 1. Cones at a column -/

/-- the cone of an event whose locations and readings are at column `c` is covered by symbolic
locations of column `c` -/
theorem Cv_regO_col {e : OEv} {c : Fin 7}
    (hL : ∀ i, ∀ o ∈ eL X.kind2 t e i, o ∈ oLocs t [] ∧ o.col = some c)
    (hA : ∀ b ∈ eA X.kind2 t e, b.1 ∈ oRds t [] ∧ b.1.col = some c) :
    X.Cv t (fun x => scol x = some c) (X.regO t e) := by
  rw [X.regO_eq]
  refine Cv_union (Cv_biUnion fun i _ => Cv_image fun o ho => hL i o ho) ?_
  refine Cv_biUnion fun b hb => ?_
  exact Cv_R1f (hA b (List.mem_toFinset.mp hb)).1 (fun ℓ => (hA b (List.mem_toFinset.mp hb)).2) b.2

lemma Cv_regO_leaf {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (s : Bool) (c : Fin 7) :
    X.Cv t (fun x => scol x = some c) (X.regO t (.leaf p (r2 s c))) := by
  have h := leafEv_mem (kind2 := X.kind2) hp (r2_range s c).1 (r2_range s c).2
  have hc := leafEv_col X.kind2 t p s c
  exact Cv_regO_col (fun i o ho => ⟨(h.1 i o ho).1, hc.1 i o ho⟩)
    (fun b hb => ⟨(h.2 b hb).1, hc.2 b hb⟩)

lemma Cv_regO_step {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) :
    X.Cv t (fun x => scol x = some c) (X.regO t (.step p a j c)) := by
  have h := stepEv_mem (kind2 := X.kind2) hp ha hj c
  exact Cv_regO_col (fun i o ho => ⟨(h.1 i o ho).1, (h.1 i o ho).2.1⟩)
    (fun b hb => ⟨(h.2 b hb).1, (h.2 b hb).2.1⟩)

lemma col_ne {c c' : Fin 7} (h : c ≠ c') :
    ∀ x : SLoc, scol x = some c → scol x = some c' → False := fun x h1 h2 =>
  h (Option.some_injective _ (h1.symm.trans h2))

/-! ## 2. The disjointness fields of `GoodCR` -/

/-- **leaf: the old and last cones of distinct columns are disjoint** -/
theorem leaf_col_disj (hinj : X.InjT t) {p : TPos} {pi : Bool → ℝ}
    {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ} (hp : subAtG t p = some (.leaf pi mu))
    (s : Bool) (c c' : Fin 7) (hcc : c ≠ c') :
    Disjoint (((X.ocT t).leafDoE p s c).biUnion (X.regO t) ∪
        ((X.ocT t).leafDlE p s c).biUnion (X.regO t))
      (((X.ocT t).leafDoE p s c').biUnion (X.regO t) ∪
        ((X.ocT t).leafDlE p s c').biUnion (X.regO t)) := by
  have e : ∀ c'', ((X.ocT t).leafDoE p s c'').biUnion (X.regO t) ∪
      ((X.ocT t).leafDlE p s c'').biUnion (X.regO t) = X.regO t (.leaf p (r2 s c'')) := by
    intro c''
    show (∅ : Finset OEv).biUnion (X.regO t) ∪ ({OEv.leaf p (r2 s c'')} : Finset OEv).biUnion
      (X.regO t) = _
    rw [Finset.biUnion_empty, Finset.singleton_biUnion, Finset.empty_union]
  rw [e, e]
  exact disj_Cv hinj (Cv_regO_leaf hp s c) (Cv_regO_leaf hp s c') (col_ne hcc)

lemma isAttAt_iff {p : TPos} {k : ℕ} (h : isAttAt t p k = true) :
    ∃ x np l r, subAtG t p = some (.node x np l r) ∧ k < np.K := by
  unfold isAttAt at h
  rcases hp : subAtG t p with _ | t'
  · rw [hp] at h; simp at h
  · rw [hp] at h
    cases t' with
    | leaf pi mu => simp at h
    | node x np l r => exact ⟨x, np, l, r, rfl, by simpa using h⟩

lemma isLeafAt_iff {p : TPos} (h : isLeafAt t p = true) :
    ∃ pi mu, subAtG t p = some (.leaf pi mu) := by
  unfold isLeafAt at h
  rcases hp : subAtG t p with _ | t'
  · rw [hp] at h; simp at h
  · rw [hp] at h
    cases t' with
    | leaf pi mu => exact ⟨pi, mu, rfl⟩
    | node x np l r => simp at h

/-- the column-local step sources of column `c'` are at column `c'` -/
lemma Cv_St0c (p : TPos) (k : ℕ) (c' : Fin 7) :
    X.Cv t (fun x => scol x = some c') ((X.ocT t).St0c p k c') := by
  by_cases h : isAttAt t p k = true
  · obtain ⟨x, np, l, r, hp, hk⟩ := isAttAt_iff h
    rw [X.ocT_St0c h]
    refine Cv_embO fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_, stepOLocs_sub hp hk (mem_stepOLocs.mpr ⟨(2, false), c', i, by simp [stepCls], rfl⟩),
      rfl, rfl⟩
  · have : (X.ocT t).St0c p k c' = ∅ := by
      show (if isAttAt t p k then X.St0cR p k c' else ∅) = ∅
      rw [if_neg h]
    rw [this]; exact Cv_empty

/-- **node: a measurement cone of column `c` avoids the column-local step sources of every other
column** -/
theorem meas_St0c_disj (hinj : X.InjT t) {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) :
    ∀ c c', c ≠ c' → ∀ e ∈ (X.ocT t).measE p k c, Disjoint (X.regO t e) ((X.ocT t).St0c p k c') := by
  intro c c' hcc e he
  rw [Finset.mem_singleton.mp he]
  exact disj_Cv hinj (Cv_regO_step hp hk (Or.inl rfl) c) (Cv_St0c p k c') (col_ne hcc)

/-- **node: measurement cones of distinct columns are disjoint** -/
theorem meas_col_disj (hinj : X.InjT t) {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) :
    ∀ c c', c ≠ c' → Disjoint (((X.ocT t).measE p k c).biUnion (X.regO t))
      (((X.ocT t).measE p k c').biUnion (X.regO t)) := by
  intro c c' hcc
  show Disjoint (({OEv.step p k 3 c} : Finset OEv).biUnion (X.regO t))
    (({OEv.step p k 3 c'} : Finset OEv).biUnion (X.regO t))
  rw [Finset.singleton_biUnion, Finset.singleton_biUnion]
  exact disj_Cv hinj (Cv_regO_step hp hk (Or.inl rfl) c) (Cv_regO_step hp hk (Or.inl rfl) c')
    (col_ne hcc)

lemma fe_mem (s : Bool) : fe s = 3 ∨ fe s = 4 ∨ fe s = 5 := by
  cases s <;> simp [fe]

/-- **node: fresh cones of distinct columns are disjoint** -/
theorem fresh_col_disj (hinj : X.InjT t) {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) :
    ∀ s c c', c ≠ c' → Disjoint (((X.ocT t).freshE p k s c).biUnion (X.regO t))
      (((X.ocT t).freshE p k s c').biUnion (X.regO t)) := by
  intro s c c' hcc
  show Disjoint (({OEv.step p k (fe s) c} : Finset OEv).biUnion (X.regO t))
    (({OEv.step p k (fe s) c'} : Finset OEv).biUnion (X.regO t))
  rw [Finset.singleton_biUnion, Finset.singleton_biUnion]
  exact disj_Cv hinj (Cv_regO_step hp hk (fe_mem s) c) (Cv_regO_step hp hk (fe_mem s) c')
    (col_ne hcc)

/-! ## 3. The address condition `B_base` -/

lemma Cv_locsL {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) {ks : Finset ℕ} {P : SLoc → Prop}
    (hks : ∀ k ∈ ks, k < 54) (hP : ∀ k ∈ ks, ∀ b i, P (.inl (.leaf p (k, b) i))) :
    X.Cv t P (X.locsL p ks) := by
  unfold locsL
  refine Cv_biUnion fun k hk => Cv_embO fun y hy => ?_
  obtain ⟨⟨b, i⟩, -, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨_, leafOLocs_sub hp (mem_leafOLocs.mpr ⟨(k, b), i, hks k hk, rfl⟩), hP k hk b i, rfl⟩

/-- every source of an address is a symbolic location of the tree with that address -/
theorem Cv_base (ev : OEv → Finset (Finset S)) (a : SAddr (Fin 7)) :
    X.Cv t (fun x => saddr x = a) (((X.ocT t).toOCone.ph ev).base a) := by
  cases a with
  | leafO p =>
    show X.Cv t _ ((X.ocT t).leafT p)
    by_cases h : isLeafAt t p = true
    · obtain ⟨pi, mu, hp⟩ := isLeafAt_iff h
      rw [X.ocT_leafT hp]
      unfold leafTR
      refine Cv_union (Cv_locsL hp (fun k hk => by simp at hk; omega)
        (fun k hk b i => ?_)) (Cv_rdsR fun r hr => ?_)
      · show kaddr p k = _
        unfold kaddr; rw [if_pos (by simpa using hk)]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hk
        refine ⟨leafRds_sub hp (mem_leafRds.mpr ⟨k, by omega, rfl⟩), fun ℓ => ?_⟩
        show kaddr p k = _
        unfold kaddr; rw [if_pos (by omega)]
    · have : (X.ocT t).leafT p = ∅ := by
        show (if isLeafAt t p then X.leafTR p else ∅) = ∅
        rw [if_neg h]
      rw [this]; exact Cv_empty
  | leafL p c =>
    show X.Cv t _ ((X.ocT t).leafL p c)
    by_cases h : isLeafAt t p = true
    · obtain ⟨pi, mu, hp⟩ := isLeafAt_iff h
      rw [X.ocT_leafL hp]
      unfold leafLR
      have hk : ∀ k ∈ ({r2 false c, r2 true c} : Finset ℕ), k = r2 false c ∨ k = r2 true c := by
        intro k hk; simpa using hk
      refine Cv_union (Cv_locsL hp (fun k h' => ?_) (fun k h' b i => ?_)) (Cv_rdsR fun r hr => ?_)
      · rcases hk k h' with rfl | rfl <;> exact (r2_range _ _).2
      · show kaddr p k = _
        rcases hk k h' with rfl | rfl <;> exact kaddr_r2 p _ c
      · obtain ⟨k, h', rfl⟩ := Finset.mem_image.mp hr
        refine ⟨leafRds_sub hp (mem_leafRds.mpr ⟨k, Or.inr ?_, rfl⟩), fun ℓ => ?_⟩
        · rcases hk k h' with rfl | rfl <;> exact r2_range _ _
        · show kaddr p k = _
          rcases hk k h' with rfl | rfl <;> exact kaddr_r2 p _ c
    · have : (X.ocT t).leafL p c = ∅ := by
        show (if isLeafAt t p then X.leafLR p c else ∅) = ∅
        rw [if_neg h]
      rw [this]; exact Cv_empty
  | stepO p k =>
    show X.Cv t _ ((X.ocT t).St0 p k)
    by_cases h : isAttAt t p k = true
    · obtain ⟨x, np, l, r, hp, hk⟩ := isAttAt_iff h
      rw [X.ocT_St0 h]
      unfold St0R
      refine Cv_biUnion fun c _ => Cv_union (Cv_embO fun y hy => ?_) (Cv_embO fun y hy => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨_, stepOLocs_sub hp hk (mem_stepOLocs.mpr ⟨(2, false), c, i, by simp [stepCls], rfl⟩),
          by simp [saddr, OLoc.addr], rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨_, stepOLocs_sub hp hk (mem_stepOLocs.mpr ⟨(3, true), c, i, by simp [stepCls], rfl⟩),
          by simp [saddr, OLoc.addr], rfl⟩
    · have : (X.ocT t).St0 p k = ∅ := by
        show (if isAttAt t p k then X.St0R p k else ∅) = ∅
        rw [if_neg h]
      rw [this]; exact Cv_empty
  | stepF p k c =>
    show X.Cv t _ ((X.ocT t).Src p k c)
    by_cases h : isAttAt t p k = true
    · obtain ⟨x, np, l, r, hp, hk⟩ := isAttAt_iff h
      rw [X.ocT_Src h]
      unfold SrcR
      refine Cv_union (Cv_biUnion fun j hj => Cv_embO fun y hy => ?_) (Cv_rdsR fun r hr => ?_)
      · obtain ⟨⟨b, i⟩, -, rfl⟩ := Finset.mem_image.mp hy
        have hj' : j = 4 ∨ j = 5 := by simpa using hj
        refine ⟨_, stepOLocs_sub hp hk (mem_stepOLocs.mpr ⟨(j, b), c, i, ?_, rfl⟩), ?_, rfl⟩
        · rcases hj' with rfl | rfl <;> cases b <;> simp [stepCls]
        · show (if j = 2 ∨ j = 3 then SAddr.stepO p k else SAddr.stepF p k c) = _
          rw [if_neg (by omega)]
      · have hr' : r = .step p k 4 c ∨ r = .step p k 5 c := by simpa using hr
        refine ⟨stepRds_sub hp hk (mem_stepRds.mpr ?_), fun ℓ => ?_⟩
        · rcases hr' with rfl | rfl
          · exact ⟨4, c, Or.inl rfl, rfl⟩
          · exact ⟨5, c, Or.inr rfl, rfl⟩
        · rcases hr' with rfl | rfl <;> rfl
    · have : (X.ocT t).Src p k c = ∅ := by
        show (if isAttAt t p k then X.SrcR p k c else ∅) = ∅
        rw [if_neg h]
      rw [this]; exact Cv_empty

/-- **`B_base`: distinct addresses have disjoint source sets.** -/
theorem B_base (hinj : X.InjT t) (ev : OEv → Finset (Finset S)) :
    ∀ a b : SAddr (Fin 7), a ≠ b →
      Disjoint (((X.ocT t).toOCone.ph ev).base a) (((X.ocT t).toOCone.ph ev).base b) :=
  fun a b hab => disj_Cv hinj (Cv_base ev a) (Cv_base ev b) fun x h1 h2 => hab (h1.symm.trans h2)

/-! ## 4. `GoodCR` from the numeric fields -/

theorem goodCR_at (hinj : X.InjT t) {ev : OEv → Finset (Finset S)}
    (hev : ∀ e, X.evO t e ⊆ ev e) {v : OEv → ℝ} :
    ∀ (t' : T2T) (p : TPos), subAtG t p = some t' → OK2 X.kind2 t' →
      NumCR (X.ocT t) v t' p → GoodCR (X.ocT t) ev (X.regO t) v t' p := by
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p hp _ hnum
    obtain ⟨h1, h2⟩ := hnum
    refine ⟨h1, h2, leaf_junk_sub hp, fun s c e he => ?_, leaf_last_sub hp,
      fun s c c' hcc => leaf_col_disj hinj hp s c c' hcc⟩
    exact absurd he (Finset.notMem_empty _)
  | node x np l r ihl ihr =>
    intro p hp hOK hnum k hk
    obtain ⟨hnl, hnr, hgm, hgf, hrho⟩ := hnum k hk
    have hl : subAtG t ((false, k) :: p) = some l := by simpa using subAtG_child hp hk false
    have hr : subAtG t ((true, k) :: p) = some r := by simpa using subAtG_child hp hk true
    exact ⟨ihl _ hl hOK.2.2.1 hnl, ihr _ hr hOK.2.2.2 hnr, fun c => st0c_sub p k c,
      meas_sub hp hk, meas_St0c_disj hinj hp hk, meas_col_disj hinj hp hk, hgm,
      fresh_sub hp hk, fresh_col_disj hinj hp hk, hgf, rej_sub hp hk, hrho,
      X.accept_rule hev hp hOK hk⟩

/-- **`GoodCR` for an outer tree from its numeric fields.** Under the injectivity hypothesis,
for every tree with `OK2`, every bad-event family `ev ⊇ evO` and all weights `v`, the only
hypotheses left are the five numeric fields `NumCR`. -/
theorem goodCR_of_num (hinj : X.InjT t) (hOK : OK2 X.kind2 t) {ev : OEv → Finset (Finset S)}
    (hev : ∀ e, X.evO t e ⊆ ev e) {v : OEv → ℝ} (hnum : NumCR (X.ocT t) v t []) :
    GoodCR (X.ocT t) ev (X.regO t) v t [] :=
  goodCR_at hinj hev t [] rfl hOK hnum

end OCtx

end FactoryOuter

#print axioms FactoryOuter.OCtx.leaf_col_disj
#print axioms FactoryOuter.OCtx.meas_St0c_disj
#print axioms FactoryOuter.OCtx.meas_col_disj
#print axioms FactoryOuter.OCtx.fresh_col_disj
#print axioms FactoryOuter.OCtx.B_base
#print axioms FactoryOuter.OCtx.goodCR_of_num

end FTQC
