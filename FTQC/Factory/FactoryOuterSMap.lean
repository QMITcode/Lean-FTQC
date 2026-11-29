/-
Stage 11S, part 6: transport to a larger event type, and independence from events outside the
tree.

* `blkT_congr`, `blkT_ocT_congr`: the delivered blocks `blkT` depend on the bad-event family
  only through the events of the tree (`oEvs t []`).
* `goodCR_congr`: so does `GoodCR (ocT t) ev reg v` (in `ev`, `reg` and `v`).
* `goodCR_of_num_w`: `goodCR_of_num` with `ev ⊇ evO` and `reg = regO` required on the tree's
  events only (so the assembly may give the events outside the tree empty cones).
* `sound_root_w`: the soundness at the root (11A) under the same weak hypothesis.
* `goodCR_mapE`, `base_mapE`: `GoodCR` and `B_base` of `(ocT t).mapE f` for `ev`, `reg`, `v` given
  on a larger event type; `goodCR_mapE_of_num`, `B_base_mapE`: the packaged statements for the
  assembly.
-/
import Mathlib
import FTQC.Factory.FactoryOuterGood
import FTQC.Factory.FactoryOuterSLoc
import FTQC.Factory.FactoryOuterSCone
import FTQC.Factory.FactoryOuterSGood

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-! ## 1. `blkT` depends only on the event fields at the tree's positions -/

section Congr

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]

/-- two physical realizations agree on the event fields used by `blkT` at the tree's
positions -/
def AgreeT (ph ph' : TPhys S C) : TTree C → TPos → Prop
  | .leaf _ _, p => ph.leafJ p = ph'.leafJ p ∧ ph.leafDo p = ph'.leafDo p ∧
      ph.leafDl p = ph'.leafDl p
  | .node _ np l r, p => ph.R p = ph'.R p ∧ ∀ k < np.K, ph.M p k = ph'.M p k ∧
      ph.f p k = ph'.f p k ∧ AgreeT ph ph' l ((false, k) :: p) ∧ AgreeT ph ph' r ((true, k) :: p)

lemma deliv_congr {R Ev Ev' : ℕ → Finset (Finset S)} {K : ℕ} (h : ∀ k < K, Ev k = Ev' k) :
    deliv R Ev K = deliv R Ev' K := by
  ext F
  simp only [mem_deliv]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩; exact ⟨k, hk, h1, h2, h k hk ▸ h3⟩
  · rintro ⟨k, hk, h1, h2, h3⟩; exact ⟨k, hk, h1, h2, (h k hk).symm ▸ h3⟩

theorem blkT_congr (ph ph' : TPhys S C) :
    ∀ (t : TTree C) (p : TPos), AgreeT ph ph' t p → blkT ph t p = blkT ph' t p := by
  intro t
  induction t with
  | leaf pi mu =>
    intro p h
    obtain ⟨h1, h2, h3⟩ := h
    show (ph.leafJ p, ph.leafDo p, ph.leafDl p) = (ph'.leafJ p, ph'.leafDo p, ph'.leafDl p)
    rw [h1, h2, h3]
  | node x np l r ihl ihr =>
    intro p h
    obtain ⟨hR, hk⟩ := h
    have ha : ∀ k < np.K, blkT ph l ((false, k) :: p) = blkT ph' l ((false, k) :: p) :=
      fun k hk' => ihl _ (hk k hk').2.2.1
    have hb : ∀ k < np.K, blkT ph r ((true, k) :: p) = blkT ph' r ((true, k) :: p) :=
      fun k hk' => ihr _ (hk k hk').2.2.2
    show nodeEvT ph np x p _ _ = nodeEvT ph' np x p _ _
    unfold nodeEvT
    rw [hR]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · funext s
      congr 1
      refine deliv_congr fun k hk' => ?_
      rw [ha k hk', hb k hk']
      simp only [evKT, (hk k hk').1, (hk k hk').2.1]
    · funext s c
      refine deliv_congr fun k hk' => ?_
      rw [ha k hk', hb k hk']
      simp only [evKT, (hk k hk').1, (hk k hk').2.1]
    · funext s c
      exact deliv_congr fun k hk' => by rw [(hk k hk').2.1]

lemma anyEv_congr {ι : Type*} {ev ev' : ι → Finset (Finset S)} {E : Finset ι}
    (h : ∀ e ∈ E, ev e = ev' e) : anyEv ev E = anyEv ev' E := by
  ext F
  simp only [mem_anyEv]
  constructor
  · rintro ⟨e, he, hF⟩; exact ⟨e, he, h e he ▸ hF⟩
  · rintro ⟨e, he, hF⟩; exact ⟨e, he, (h e he).symm ▸ hF⟩

/-- the regions of the realization do not depend on the bad events -/
lemma lastT_ev {ι : Type*} (oc : OCone S ι C) (ev ev' : ι → Finset (Finset S)) (t : TTree C)
    (p : TPos) : lastT (oc.ph ev) t p = lastT (oc.ph ev') t p := by
  cases t <;> rfl

lemma oldT_ev {ι : Type*} (oc : OCone S ι C) (ev ev' : ι → Finset (Finset S)) :
    ∀ (t : TTree C) (p : TPos), oldT (oc.ph ev) t p = oldT (oc.ph ev') t p := by
  intro t
  induction t with
  | leaf pi mu => intro p; rfl
  | node x np l r ihl ihr =>
    intro p
    simp only [oldT, ihl, ihr, lastT_ev oc ev ev']
    rfl

lemma attOld_ev {ι : Type*} (oc : OCone S ι C) (ev ev' : ι → Finset (Finset S)) (l r : TTree C)
    (p : TPos) (k : ℕ) : attOld (oc.ph ev) l r p k = attOld (oc.ph ev') l r p k := by
  simp only [attOld, oldT_ev oc ev ev', lastT_ev oc ev ev']
  rfl

end Congr

/-! ## 2. The events of `ocT` are the tree's -/

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] {X : OCtx S} {t : T2T}

lemma leafEv_in {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) {k : ℕ} (h1 : 26 ≤ k) (h2 : k < 54) :
    OEv.leaf p k ∈ oEvs t [] :=
  oEvs_sub hp (by simp only [oEvs]; exact mem_leafEvs.mpr ⟨k, h1, h2, rfl⟩)

lemma stepEv_in {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) : OEv.step p a j c ∈ oEvs t [] :=
  oEvs_sub hp (by
    simp only [oEvs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    exact ⟨a, ha, Or.inr (mem_stepEvs.mpr ⟨j, c, hj, rfl⟩)⟩)

lemma r1_range (s : Bool) (b : Fin 7) : 26 ≤ r1 s b ∧ r1 s b < 54 := by
  unfold r1; cases s <;> simp <;> omega

lemma leafJE_sub {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (s : Bool) : (X.ocT t).leafJE p s ⊆ oEvs t [] := by
  intro e he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp he
  exact leafEv_in hp (r1_range s b).1 (r1_range s b).2

lemma leafDlE_sub {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (s : Bool) (c : Fin 7) :
    (X.ocT t).leafDlE p s c ⊆ oEvs t [] := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  exact leafEv_in hp (r2_range s c).1 (r2_range s c).2

lemma measE_sub {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) (c : Fin 7) :
    (X.ocT t).measE p k c ⊆ oEvs t [] := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  exact stepEv_in hp hk (Or.inl rfl) c

lemma freshE_sub {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) (s : Bool) (c : Fin 7) :
    (X.ocT t).freshE p k s c ⊆ oEvs t [] := by
  intro e he
  rw [Finset.mem_singleton.mp he]
  exact stepEv_in hp hk (fe_mem s) c

lemma rejE_sub {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) :
    (X.ocT t).rejE p k ⊆ oEvs t [] := by
  intro e he
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp he
  exact stepEv_in hp hk (Or.inl rfl) c

/-- the realizations of two bad-event families that agree on the tree's events agree on the
tree -/
theorem agree_ocT {ev ev' : OEv → Finset (Finset S)} (h : ∀ e ∈ oEvs t [], ev e = ev' e) :
    ∀ (t' : T2T) (p : TPos), subAtG t p = some t' →
      AgreeT ((X.ocT t).toOCone.ph ev) ((X.ocT t).toOCone.ph ev') t'.forget p := by
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p hp
    refine ⟨funext fun s => anyEv_congr fun e he => h e (leafJE_sub hp s he),
      funext fun s => funext fun c => rfl,
      funext fun s => funext fun c => anyEv_congr fun e he => h e (leafDlE_sub hp s c he)⟩
  | node x np l r ihl ihr =>
    intro p hp
    refine ⟨rfl, fun k hk => ⟨funext fun c => anyEv_congr fun e he => h e (measE_sub hp hk c he),
      funext fun s => funext fun c => anyEv_congr fun e he => h e (freshE_sub hp hk s c he),
      ihl _ (by simpa using subAtG_child hp hk false), ihr _ (by simpa using subAtG_child hp hk true)⟩⟩

/-- **`blkT` of a subtree depends only on the tree's events** -/
theorem blkT_ocT_congr {ev ev' : OEv → Finset (Finset S)} (h : ∀ e ∈ oEvs t [], ev e = ev' e)
    {t' : T2T} {p : TPos} (hp : subAtG t p = some t') :
    blkT ((X.ocT t).toOCone.ph ev) t'.forget p = blkT ((X.ocT t).toOCone.ph ev') t'.forget p :=
  blkT_congr _ _ _ _ (agree_ocT h t' p hp)

/-! ## 3. `GoodCR` depends only on the tree's events -/

theorem goodCR_congr {ev ev' : OEv → Finset (Finset S)} {reg reg' : OEv → Finset S}
    {v v' : OEv → ℝ} (hE : ∀ e ∈ oEvs t [], ev e = ev' e ∧ reg e = reg' e ∧ v e = v' e) :
    ∀ (t' : T2T) (p : TPos), subAtG t p = some t' →
      GoodCR (X.ocT t) ev reg v t' p → GoodCR (X.ocT t) ev' reg' v' t' p := by
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p hp hg
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
    have hJ := leafJE_sub (X := X) hp
    have hD := leafDlE_sub (X := X) hp
    have hDo : ∀ s c, (X.ocT t).leafDoE p s c = ∅ := fun _ _ => rfl
    refine ⟨fun s => ?_, fun s A A' hd hn => ?_, fun s e he => ?_, fun s c e he => ?_,
      fun s c e he => ?_, fun s c c' hcc => ?_⟩
    · rw [← Finset.sum_congr rfl fun e he => (hE e (hJ s he)).2.2]; exact h1 s
    · have e1 : colMu v' ((X.ocT t).leafDoE p s) A = colMu v ((X.ocT t).leafDoE p s) A := by
        unfold colMu; simp only [hDo, Finset.sum_empty]
      have e2 : colMu v' ((X.ocT t).leafDlE p s) A' = colMu v ((X.ocT t).leafDlE p s) A' := by
        unfold colMu
        exact Finset.prod_congr rfl fun c _ =>
          Finset.sum_congr rfl fun e he => (hE e (hD s c he)).2.2.symm
      rw [e1, e2]; exact h2 s A A' hd hn
    · rw [← (hE e (hJ s he)).2.1]; exact h3 s e he
    · rw [hDo] at he; exact absurd he (Finset.notMem_empty _)
    · rw [← (hE e (hD s c he)).2.1]; exact h5 s c e he
    · have e : ∀ c'', ((X.ocT t).leafDoE p s c'').biUnion reg' ∪
          ((X.ocT t).leafDlE p s c'').biUnion reg' =
          ((X.ocT t).leafDoE p s c'').biUnion reg ∪ ((X.ocT t).leafDlE p s c'').biUnion reg := by
        intro c''
        rw [hDo, Finset.biUnion_empty, Finset.biUnion_empty,
          Finset.biUnion_congr rfl fun e he => (hE e (hD s c'' he)).2.1.symm]
      rw [e, e]; exact h6 s c c' hcc
  | node x np l r ihl ihr =>
    intro p hp hg k hk
    obtain ⟨hl, hr, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg k hk
    have hpl : subAtG t ((false, k) :: p) = some l := by simpa using subAtG_child hp hk false
    have hpr : subAtG t ((true, k) :: p) = some r := by simpa using subAtG_child hp hk true
    have hM := measE_sub (X := X) hp hk
    have hF := freshE_sub (X := X) hp hk
    have hRj := rejE_sub (X := X) hp hk
    have eM : ∀ c, ((X.ocT t).measE p k c).biUnion reg' = ((X.ocT t).measE p k c).biUnion reg :=
      fun c => Finset.biUnion_congr rfl fun e he => (hE e (hM c he)).2.1.symm
    have eF : ∀ s c, ((X.ocT t).freshE p k s c).biUnion reg' =
        ((X.ocT t).freshE p k s c).biUnion reg :=
      fun s c => Finset.biUnion_congr rfl fun e he => (hE e (hF s c he)).2.1.symm
    have eB : ∀ (d : Bool) (t'' : T2T), subAtG t ((d, k) :: p) = some t'' →
        blkT ((X.ocT t).toOCone.ph ev') t''.forget ((d, k) :: p) =
          blkT ((X.ocT t).toOCone.ph ev) t''.forget ((d, k) :: p) :=
      fun d t'' h => (blkT_ocT_congr (fun e he => (hE e he).1) h).symm
    refine ⟨ihl _ hpl hl, ihr _ hpr hr, h3, fun c e he => ?_, fun c c' hcc e he => ?_,
      fun c c' hcc => ?_, fun A hA => ?_, fun s c e he => ?_, fun s c c' hcc => ?_,
      fun s A hA => ?_, fun e he => ?_, ?_, fun F hF => ?_⟩
    · rw [← (hE e (hM c he)).2.1, lastT_ev _ ev' ev, lastT_ev _ ev' ev]; exact h4 c e he
    · rw [← (hE e (hM c he)).2.1]; exact h5 c c' hcc e he
    · rw [eM, eM]; exact h6 c c' hcc
    · have e1 : colMu v' ((X.ocT t).measE p k) A = colMu v ((X.ocT t).measE p k) A := by
        unfold colMu
        exact Finset.prod_congr rfl fun c _ =>
          Finset.sum_congr rfl fun e he => (hE e (hM c he)).2.2.symm
      rw [e1]; exact h7 A hA
    · rw [← (hE e (hF s c he)).2.1, lastT_ev _ ev' ev, lastT_ev _ ev' ev]; exact h8 s c e he
    · rw [eF, eF]; exact h9 s c c' hcc
    · have e1 : colMu v' ((X.ocT t).freshE p k s) A = colMu v ((X.ocT t).freshE p k s) A := by
        unfold colMu
        exact Finset.prod_congr rfl fun c _ =>
          Finset.sum_congr rfl fun e he => (hE e (hF s c he)).2.2.symm
      rw [e1]; exact h10 s A hA
    · rw [← (hE e (hRj he)).2.1, attOld_ev _ ev' ev]; exact h11 e he
    · rw [← Finset.sum_congr rfl fun e he => (hE e (hRj he)).2.2]; exact h12
    · have hF' : F ∈ (X.ocT t).R p k := hF
      rw [eB false l hpl, eB true r hpr,
        anyEv_congr (ev := ev') (ev' := ev) fun e he => ((hE e (hRj he)).1).symm]
      exact h13 F hF'

/-! ## 4. The weak forms for the assembly -/

/-- a bad-event family that contains `evO` on every event -/
noncomputable def evPad (X : OCtx S) (t : T2T) (ev : OEv → Finset (Finset S)) :
    OEv → Finset (Finset S) :=
  fun e => if e ∈ oEvs t [] then ev e else ev e ∪ X.evO t e

lemma evPad_sup {ev : OEv → Finset (Finset S)} (hev : ∀ e ∈ oEvs t [], X.evO t e ⊆ ev e) :
    ∀ e, X.evO t e ⊆ evPad X t ev e := by
  intro e
  unfold evPad
  split_ifs with h
  · exact hev e h
  · exact Finset.subset_union_right

lemma evPad_eq {ev : OEv → Finset (Finset S)} : ∀ e ∈ oEvs t [], evPad X t ev e = ev e :=
  fun e he => by unfold evPad; rw [if_pos he]

/-- **`goodCR_of_num` with hypotheses on the tree's events only**: `ev ⊇ evO`, `reg = regO`
on `oEvs t []`; nothing is assumed on other events. -/
theorem goodCR_of_num_w (hinj : X.InjT t) (hOK : OK2 X.kind2 t) {ev : OEv → Finset (Finset S)}
    (hev : ∀ e ∈ oEvs t [], X.evO t e ⊆ ev e) {reg : OEv → Finset S}
    (hreg : ∀ e ∈ oEvs t [], reg e = X.regO t e) {v : OEv → ℝ} (hnum : NumCR (X.ocT t) v t []) :
    GoodCR (X.ocT t) ev reg v t [] :=
  goodCR_congr (fun e he => ⟨evPad_eq e he, (hreg e he).symm, rfl⟩) t [] rfl
    (goodCR_of_num hinj hOK (evPad_sup hev) hnum)

/-- **soundness at the root (11A) with `ev ⊇ evO` on the tree's events only** -/
theorem sound_root_w (hOK : OK2 X.kind2 t) {ev : OEv → Finset (Finset S)}
    (hev : ∀ e ∈ oEvs t [], X.evO t e ⊆ ev e) :
    X.C2ok (X.stat t []) (X.blk2 t []).1 (X.blk2 t []).2 ∧
    ∀ (F : Finset S) (s : Bool), F ∉ (blkT (X.phT t ev) t.forget []).1 s →
      ∃ d : Fin 7 → ZMod 2, (fun c => Steane.par ((X.blk2 t []).2 F c s)) + d ∈ triv X.kind2 s ∧
        ∀ c, d c ≠ 0 → F ∈ (blkT (X.phT t ev) t.forget []).2.1 s c ∪
          (blkT (X.phT t ev) t.forget []).2.2 s c := by
  have hb : blkT (X.phT t (evPad X t ev)) t.forget [] = blkT (X.phT t ev) t.forget [] :=
    blkT_ocT_congr (fun e he => evPad_eq e he) rfl
  have h := X.sound_root (evPad_sup hev) hOK
  rw [hb] at h
  exact h

end OCtx

/-! ## 5. Transport along an injection of events -/

section Map

variable {S : Type*} [DecidableEq S] [Fintype S] {ι ι' : Type*} [DecidableEq ι']

lemma biUnion_map' {T : Type*} [DecidableEq T] (E : Finset ι) (f : ι ↪ ι') (g : ι' → Finset T) :
    (E.map f).biUnion g = E.biUnion (g ∘ f) := by
  ext y; simp

lemma colMu_map (v : ι' → ℝ) (f : ι ↪ ι') (E : Fin 7 → Finset ι) (A : Finset (Fin 7)) :
    colMu v (fun c => (E c).map f) A = colMu (v ∘ f) E A := by
  unfold colMu; simp [Finset.sum_map]

/-- **`GoodCR` of the renamed cone data**, for bad events, cones and weights on the larger
event type. -/
theorem goodCR_mapE (oc : OConeR S ι (Fin 7)) (f : ι ↪ ι') (ev' : ι' → Finset (Finset S))
    (reg' : ι' → Finset S) (v' : ι' → ℝ) :
    ∀ (t : TTreeG (Fin 7)) (p : TPos), GoodCR oc (ev' ∘ f) (reg' ∘ f) (v' ∘ f) t p →
      GoodCR (oc.mapE f) ev' reg' v' t p := by
  intro t
  induction t with
  | leaf pi mu =>
    intro p hg
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
    refine ⟨fun s => ?_, fun s A A' hd hn => ?_, fun s e he => ?_, fun s c e he => ?_,
      fun s c e he => ?_, fun s c c' hcc => ?_⟩
    · show ∑ e ∈ (oc.leafJE p s).map f, v' e ≤ _
      rw [Finset.sum_map]; exact h1 s
    · show colMu v' (fun c => (oc.leafDoE p s c).map f) A *
        colMu v' (fun c => (oc.leafDlE p s c).map f) A' ≤ _
      rw [colMu_map, colMu_map]; exact h2 s A A' hd hn
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h3 s e0 he0
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h4 s c e0 he0
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h5 s c e0 he0
    · show Disjoint (((oc.leafDoE p s c).map f).biUnion reg' ∪ ((oc.leafDlE p s c).map f).biUnion reg')
        (((oc.leafDoE p s c').map f).biUnion reg' ∪ ((oc.leafDlE p s c').map f).biUnion reg')
      simp only [biUnion_map']
      exact h6 s c c' hcc
  | node x np l r ihl ihr =>
    intro p hg k hk
    obtain ⟨hl, hr, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg k hk
    rw [ph_mapE]
    refine ⟨ihl _ hl, ihr _ hr, h3, fun c e he => ?_, fun c c' hcc e he => ?_,
      fun c c' hcc => ?_, fun A hA => ?_, fun s c e he => ?_, fun s c c' hcc => ?_,
      fun s A hA => ?_, fun e he => ?_, ?_, fun F hF => ?_⟩
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h4 c e0 he0
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h5 c c' hcc e0 he0
    · show Disjoint (((oc.measE p k c).map f).biUnion reg') (((oc.measE p k c').map f).biUnion reg')
      simp only [biUnion_map']; exact h6 c c' hcc
    · show colMu v' (fun c => (oc.measE p k c).map f) A ≤ _
      rw [colMu_map]; exact h7 A hA
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h8 s c e0 he0
    · show Disjoint (((oc.freshE p k s c).map f).biUnion reg')
        (((oc.freshE p k s c').map f).biUnion reg')
      simp only [biUnion_map']; exact h9 s c c' hcc
    · show colMu v' (fun c => (oc.freshE p k s c).map f) A ≤ _
      rw [colMu_map]; exact h10 s A hA
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he; exact h11 e0 he0
    · show ∑ e ∈ (oc.rejE p k).map f, v' e ≤ _
      rw [Finset.sum_map]; exact h12
    · have h := h13 F hF
      show _ ∨ _ ∨ _ ∨ _ ∨ F ∈ anyEv ev' ((oc.rejE p k).map f)
      rw [anyEv_map]; exact h

/-- **`B_base` of the renamed cone data** -/
theorem base_mapE (oc : OConeR S ι (Fin 7)) (f : ι ↪ ι') (ev' : ι' → Finset (Finset S))
    (h : ∀ a b : SAddr (Fin 7), a ≠ b →
      Disjoint ((oc.toOCone.ph (ev' ∘ f)).base a) ((oc.toOCone.ph (ev' ∘ f)).base b)) :
    ∀ a b : SAddr (Fin 7), a ≠ b →
      Disjoint (((oc.mapE f).toOCone.ph ev').base a) (((oc.mapE f).toOCone.ph ev').base b) := by
  rw [ph_mapE]; exact h

end Map

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] {X : OCtx S} {t : T2T} {ι' : Type*}
  [DecidableEq ι']

/-- **The packaged `B_good` for the assembly**: an injection `f` of the tree's event type into
the global one; on the image of the tree's events the global bad events contain `evO`, the
global cones are `regO`; the global weights `v'` satisfy the numeric fields (pulled back). -/
theorem goodCR_mapE_of_num (hinj : X.InjT t) (hOK : OK2 X.kind2 t) (f : OEv ↪ ι')
    {ev' : ι' → Finset (Finset S)} (hev : ∀ e ∈ oEvs t [], X.evO t e ⊆ ev' (f e))
    {reg' : ι' → Finset S} (hreg : ∀ e ∈ oEvs t [], reg' (f e) = X.regO t e) {v' : ι' → ℝ}
    (hnum : NumCR (X.ocT t) (v' ∘ f) t []) :
    GoodCR ((X.ocT t).mapE f) ev' reg' v' t [] :=
  goodCR_mapE _ f ev' reg' v' t [] (goodCR_of_num_w hinj hOK hev hreg hnum)

/-- **The packaged `B_base` for the assembly** -/
theorem B_base_mapE (hinj : X.InjT t) (f : OEv ↪ ι') (ev' : ι' → Finset (Finset S)) :
    ∀ a b : SAddr (Fin 7), a ≠ b →
      Disjoint ((((X.ocT t).mapE f).toOCone.ph ev').base a)
        ((((X.ocT t).mapE f).toOCone.ph ev').base b) :=
  base_mapE _ f ev' (B_base hinj (ev' ∘ f))

/-- `blkT` of the renamed cone data is `blkT` of the tree with the pulled-back events -/
theorem blkT_mapE (f : OEv ↪ ι') (ev' : ι' → Finset (Finset S)) (t' : T2T) (p : TPos) :
    blkT (((X.ocT t).mapE f).toOCone.ph ev') t'.forget p =
      blkT ((X.ocT t).toOCone.ph (ev' ∘ f)) t'.forget p := by
  rw [ph_mapE]

end OCtx

end FactoryOuter

#print axioms FactoryOuter.blkT_congr
#print axioms FactoryOuter.OCtx.blkT_ocT_congr
#print axioms FactoryOuter.OCtx.goodCR_congr
#print axioms FactoryOuter.OCtx.goodCR_of_num_w
#print axioms FactoryOuter.OCtx.sound_root_w
#print axioms FactoryOuter.goodCR_mapE
#print axioms FactoryOuter.base_mapE
#print axioms FactoryOuter.OCtx.goodCR_mapE_of_num
#print axioms FactoryOuter.OCtx.B_base_mapE

end FTQC
