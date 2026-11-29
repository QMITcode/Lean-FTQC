/-
Stage 10B, part 3: the inner-tree hypotheses of `TreeHypG` for the honest physical trees.

* `good`: `GoodN (physT kind emb adv t) w t []` for every tree `t` whose leaf numbers dominate
  the counts of the classification table (`NumsOK`: junk `≥ (#junk-capable) p`, moment
  `≥ ∏_c (#local at c) p`), whose node parameters satisfy `q_m, q_g ≥ 2p`, `ρ_step ≥ 14p`, and
  whose `w_min` are at most the true minimum weights (`WminOK`), for weights `0 ≤ w ≤ p` on
  the tree's locations and an embedding injective on them. The leaf and step covers are
  built from the locations; the acceptance rule is `accept_rule` (from the semantics).
* `base_disj`: the address condition `A_base` from injectivity of the embedding.
* `admN_zeroT`, `admN_plusT`: `AdmN` of the stage-8 trees, through the rational mirrors and
  `decide +kernel`.
* `inner_tree`: everything for `treeOf kind` (`zeroT` / `plusT`), weights `≤ 10⁻⁶`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Cover.Substitution
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance
import FTQC.Circuit.Pattern
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace FactoryInner

open CoverAlgebra FilterCalculus Stage3 CardForms

/-! ## 1. Covers by locations -/

section Covers

variable {S : Type*} [DecidableEq S] [Fintype S]

/-- "every coordinate of `A` has a faulty location in `L c`" is covered inside `A.biUnion L`
with weight `∏_{c ∈ A} ∑_{s ∈ L c} w s`, when the `L c` are pairwise disjoint -/
lemma locCover (w : S → ℝ) (L : Fin 7 → Finset S)
    (hL : ∀ c c', c ≠ c' → Disjoint (L c) (L c')) (A : Finset (Fin 7)) :
    ∃ E : Finset (Finset S), Covered (univ.filter fun F => ∀ c ∈ A, ∃ s ∈ L c, s ∈ F) E ∧
      (∀ G ∈ E, G ⊆ A.biUnion L) ∧ weight w E = ∏ c ∈ A, ∑ s ∈ L c, w s := by
  classical
  have hc : ∀ c, Covered (univ.filter fun F => ∃ s ∈ L c, s ∈ F)
      ((L c).image (fun s => ({s} : Finset S))) := by
    intro c F hF
    obtain ⟨s, hs, hsF⟩ := (Finset.mem_filter.mp hF).2
    exact ⟨{s}, Finset.mem_image_of_mem _ hs, Finset.singleton_subset_iff.mpr hsF⟩
  have hsub : ∀ c, ∀ G ∈ (L c).image (fun s => ({s} : Finset S)), G ⊆ L c := by
    intro c G hG
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hG
    exact Finset.singleton_subset_iff.mpr hs
  obtain ⟨GH, cGH, sGH, wGH⟩ := Substitution.allE_cover (w := w)
    (e := fun c => univ.filter fun F => ∃ s ∈ L c, s ∈ F) _ L hL hc hsub A
  refine ⟨GH, fun F hF => cGH F (Substitution.mem_allE.mpr fun c hc => ?_), sGH, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2 c hc⟩
  · rw [wGH]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold weight
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    simp [wpow]

lemma weight_singletons_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (g : ι → S) :
    weight w (I.image fun i => ({g i} : Finset S)) ≤ ∑ i ∈ I, w (g i) := by
  unfold weight
  refine (Finset.sum_image_le_of_nonneg fun G _ => wpow_nonneg hw G).trans (le_of_eq ?_)
  simp [wpow]

lemma sum_image_le' {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (g : ι → S) : ∑ s ∈ I.image g, w s ≤ ∑ i ∈ I, w (g i) :=
  Finset.sum_image_le_of_nonneg fun s _ => hw s

lemma sum_pair_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (a b : S) :
    ∑ s ∈ ({a, b} : Finset S), w s ≤ w a + w b := by
  by_cases hab : a = b
  · subst hab; simp [hw a]
  · rw [Finset.sum_pair hab]

/-- a step contract from per-coordinate location sets -/
lemma stepContract_of {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {Src L : Fin 7 → Finset S}
    {M : Fin 7 → Finset (Finset S)} {q : ℝ}
    (hM : ∀ F c, F ∈ M c → ∃ s ∈ L c, s ∈ F) (hLS : ∀ c, L c ⊆ Src c)
    (hL : ∀ c c', c ≠ c' → Disjoint (L c) (L c')) (hq : ∀ c, ∑ s ∈ L c, w s ≤ q) :
    StepContract w Src M q := by
  intro A _
  obtain ⟨E, hc, hs, hwt⟩ := locCover w L hL A
  refine ⟨E, covered_mono (fun F hF => ?_) hc, fun G hG => (hs G hG).trans
    (Finset.biUnion_mono fun c _ => hLS c), ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => hM F c ((mem_momEv.mp hF).2 c hc)⟩
  · rw [hwt]
    calc ∏ c ∈ A, ∑ s ∈ L c, w s ≤ ∏ _c ∈ A, q :=
          Finset.prod_le_prod (fun c _ => Finset.sum_nonneg fun s _ => hw s) fun c _ => hq c
      _ = q ^ A.card := Finset.prod_const q

end Covers

/-! ## 2. GoodN -/

/-- number of junk-capable locations of a leaf in a sector -/
def junkCount (kind s : Bool) : ℕ := ((range 16).filter (fun j => cls kind s j = .junk)).card
/-- number of locations of a leaf local at `c` in a sector -/
def locCount (kind s : Bool) (c : Fin 7) : ℕ :=
  ((range 16).filter (fun j => cls kind s j = .loc c)).card

/-- the numbers of the tree dominate the location counts (rate `p0` per location) -/
def NumsOK (kind : Bool) (p0 : ℝ) : T7 → Prop
  | .leaf pi mu => ∀ s, (junkCount kind s : ℝ) * p0 ≤ pi s ∧
      ∀ A : Finset (Fin 7), A.Nonempty → ∏ c ∈ A, ((locCount kind s c : ℝ) * p0) ≤ mu s A
  | .node _ tp l r => 2 * p0 ≤ tp.qm ∧ (∀ s, 2 * p0 ≤ tp.qg s) ∧ 14 * p0 ≤ tp.rhoStep ∧
      NumsOK kind p0 l ∧ NumsOK kind p0 r

lemma cls_lt {kind s : Bool} {j : ℕ} (h : cls kind s j ≠ .none) : j < 16 := by
  by_contra hj
  exact h (cls_ge kind s (by omega))

variable {S : Type*} [DecidableEq S] [Fintype S]
variable (kind : Bool) (emb : Loc → S) (adv : Finset S → S → V)

section MemSrc

variable {kind emb adv} {t : T7} {x : S}

lemma mem_leafSrc {p : TPos} : x ∈ (physT kind emb adv t).leafSrc p ↔
    ∃ ℓ ∈ locs t [], (∃ j, ℓ = .leaf p j) ∧ emb ℓ = x := by
  simp [physT]

lemma mem_St {p : TPos} {k : ℕ} : x ∈ (physT kind emb adv t).St p k ↔
    ∃ ℓ ∈ locs t [], ℓ ∈ stepLocs p k ∧ emb ℓ = x := by
  simp [physT, and_assoc]

lemma mem_Src {p : TPos} {k : ℕ} {c : Fin 7} : x ∈ (physT kind emb adv t).Src p k c ↔
    ∃ ℓ ∈ locs t [], (ℓ = .gate p k c ∨ ℓ = .meas p k c ∨ ℓ = .idle p k c) ∧ emb ℓ = x := by
  simp [physT, and_assoc]

end MemSrc

/-- **`GoodN` for the honest tree** (at every subtree position). -/
theorem good_at (t : T7) {w : S → ℝ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ ℓ ∈ locs t [], w (emb ℓ) ≤ p0) (hinj : Set.InjOn emb (locs t [] : Set Loc)) :
    ∀ (t' : T7) (p : TPos), subAt t p = some t' → locs t' p ⊆ locs t [] → WminOK kind t' →
      NumsOK kind p0 t' → GoodN (physT kind emb adv t) w t' p := by
  have inj : ∀ {ℓ ℓ'}, ℓ ∈ locs t [] → ℓ' ∈ locs t [] → emb ℓ = emb ℓ' → ℓ = ℓ' :=
    fun h h' e => hinj (Finset.mem_coe.mpr h) (Finset.mem_coe.mpr h') e
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p hp hsub hW hN s
    have hloc : ∀ j < 16, Loc.leaf p j ∈ locs t [] := fun j hj =>
      hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
    have hsrc : ∀ j < 16, emb (.leaf p j) ∈ (physT kind emb adv t).leafSrc p := fun j hj =>
      mem_leafSrc.mpr ⟨_, hloc j hj, ⟨j, rfl⟩, rfl⟩
    obtain ⟨hNJ, hNM⟩ := hN s
    constructor
    · -- junk: one singleton per junk-capable location
      refine ⟨((range 16).filter (fun j => cls kind s j = .junk)).image
        (fun j => ({emb (.leaf p j)} : Finset S)), fun F hF => ?_, fun G hG => ?_, ?_⟩
      · obtain ⟨j, hj, hin⟩ := mem_leafJ.mp hF
        have hj16 : j < 16 := cls_lt (by rw [hj]; exact Cls.noConfusion)
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj16, hj⟩), Finset.singleton_subset_iff.mpr hin⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hG
        exact Finset.singleton_subset_iff.mpr
          (hsrc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      · refine (weight_singletons_le hw0 _ _).trans ?_
        refine (Finset.sum_le_sum fun j hj => hwp _
          (hloc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact hNJ
    · intro A hA
      set L : Fin 7 → Finset S := fun c =>
        ((range 16).filter (fun j => cls kind s j = .loc c)).image (fun j => emb (.leaf p j))
        with hLdef
      have hL : ∀ c c', c ≠ c' → Disjoint (L c) (L c') := by
        intro c c' hcc
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hy'
        have hj1 := Finset.mem_filter.mp hj
        have hj1' := Finset.mem_filter.mp hj'
        have := inj (hloc j' (Finset.mem_range.mp hj1'.1)) (hloc j (Finset.mem_range.mp hj1.1)) he
        cases this
        rw [hj1.2] at hj1'
        exact hcc (Cls.loc.inj hj1'.2)
      obtain ⟨E, hc, hs, hwt⟩ := locCover w L hL A
      refine ⟨E, covered_mono (fun F hF => ?_) hc, fun G hG => (hs G hG).trans ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => ?_⟩
        obtain ⟨j, hj, hin⟩ := mem_leafD.mp ((mem_momEv.mp hF).2 c hc)
        have hj16 : j < 16 := cls_lt (by rw [hj]; exact Cls.noConfusion)
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj16, hj⟩), hin⟩
      · intro y hy
        obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact hsrc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      · rw [hwt]
        refine le_trans (Finset.prod_le_prod (fun c _ => Finset.sum_nonneg fun y _ => hw0 y)
          fun c _ => ?_) (hNM A hA)
        refine (sum_image_le' hw0 _ _).trans ?_
        refine (Finset.sum_le_sum fun j hj => hwp _
          (hloc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  | node x tp l r ihl ihr =>
    intro p hp hsub hW hN k hk
    obtain ⟨hqm, hqg, hrs, hNl, hNr⟩ := hN
    obtain ⟨hWx, hWl, hWr⟩ := hW
    have hst : ∀ ℓ ∈ stepLocs p k, ℓ ∈ locs t [] := fun ℓ h => hsub (locs_step hk h)
    have hg : ∀ c, Loc.gate p k c ∈ locs t [] := fun c => hst _ (mem_stepLocs.mpr ⟨c, Or.inl rfl⟩)
    have hm : ∀ c, Loc.meas p k c ∈ locs t [] :=
      fun c => hst _ (mem_stepLocs.mpr ⟨c, Or.inr (Or.inl rfl)⟩)
    have hi : ∀ c, Loc.idle p k c ∈ locs t [] :=
      fun c => hst _ (mem_stepLocs.mpr ⟨c, Or.inr (Or.inr rfl)⟩)
    have hgS : ∀ c, emb (.gate p k c) ∈ (physT kind emb adv t).Src p k c :=
      fun c => mem_Src.mpr ⟨_, hg c, Or.inl rfl, rfl⟩
    have hmS : ∀ c, emb (.meas p k c) ∈ (physT kind emb adv t).Src p k c :=
      fun c => mem_Src.mpr ⟨_, hm c, Or.inr (Or.inl rfl), rfl⟩
    have hiS : ∀ c, emb (.idle p k c) ∈ (physT kind emb adv t).Src p k c :=
      fun c => mem_Src.mpr ⟨_, hi c, Or.inr (Or.inr rfl), rfl⟩
    -- two step locations at different coordinates have different images
    have hcoord : ∀ {c c' : Fin 7} {ℓ ℓ' : Loc},
        (ℓ = .gate p k c ∨ ℓ = .meas p k c ∨ ℓ = .idle p k c) →
        (ℓ' = .gate p k c' ∨ ℓ' = .meas p k c' ∨ ℓ' = .idle p k c') →
        ℓ ∈ locs t [] → ℓ' ∈ locs t [] → emb ℓ = emb ℓ' → c = c' := by
      intro c c' ℓ ℓ' h h' hl hl' he
      have := inj hl hl' he
      subst this
      rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;> cases h' <;> rfl
    have hdisj2 : ∀ (f1 f2 : Fin 7 → Loc),
        (∀ c, f1 c = .gate p k c ∨ f1 c = .meas p k c ∨ f1 c = .idle p k c) →
        (∀ c, f2 c = .gate p k c ∨ f2 c = .meas p k c ∨ f2 c = .idle p k c) →
        (∀ c, f1 c ∈ locs t []) → (∀ c, f2 c ∈ locs t []) →
        ∀ c c', c ≠ c' → Disjoint ({emb (f1 c), emb (f2 c)} : Finset S) {emb (f1 c'), emb (f2 c')} := by
      intro f1 f2 h1 h2 m1 m2 c c' hcc
      rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with he | he
      · exact hcc (hcoord (h1 c) (h1 c') (m1 c) (m1 c') he)
      · exact hcc (hcoord (h1 c) (h2 c') (m1 c) (m2 c') he)
      · exact hcc (hcoord (h2 c) (h1 c') (m2 c) (m1 c') he)
      · exact hcc (hcoord (h2 c) (h2 c') (m2 c) (m2 c') he)
    refine ⟨ihl _ (by simpa using subAt_child hp hk false) ((locs_l hk).trans hsub) hWl hNl,
      ihr _ (by simpa using subAt_child hp hk true) ((locs_r hk).trans hsub) hWr hNr,
      fun c y hy => ?_, fun c c' hcc => ?_, ?_, fun s => ?_, ?_, accept_rule kind emb adv t hp
        ⟨hWx, hWl, hWr⟩ hk⟩
    · obtain ⟨ℓ, hℓ, h, rfl⟩ := mem_Src.mp hy
      exact mem_St.mpr ⟨ℓ, hℓ, mem_stepLocs.mpr ⟨c, h⟩, rfl⟩
    · rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨ℓ, hℓ, h, rfl⟩ := mem_Src.mp hy
      obtain ⟨ℓ', hℓ', h', he⟩ := mem_Src.mp hy'
      exact hcc (hcoord h h' hℓ hℓ' he.symm)
    · refine stepContract_of hw0 (L := fun c => {emb (.gate p k c), emb (.meas p k c)})
        (fun F c hF => ?_) (fun c => ?_) ?_ (fun c => ?_)
      · rcases mem_Mc.mp hF with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hgS c
        · exact hmS c
      · exact hdisj2 (fun c => .gate p k c) (fun c => .meas p k c) (fun c => Or.inl rfl)
          (fun c => Or.inr (Or.inl rfl)) hg hm
      · refine (sum_pair_le hw0 _ _).trans ?_
        linarith [hwp _ (hg c), hwp _ (hm c)]
    · refine stepContract_of hw0 (L := fun c => {emb (.gate p k c), emb (.idle p k c)})
        (fun F c hF => ?_) (fun c => ?_) ?_ (fun c => ?_)
      · rcases mem_f.mp hF with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hgS c
        · exact hiS c
      · exact hdisj2 (fun c => .gate p k c) (fun c => .idle p k c) (fun c => Or.inl rfl)
          (fun c => Or.inr (Or.inr rfl)) hg hi
      · refine (sum_pair_le hw0 _ _).trans ?_
        linarith [hwp _ (hg c), hwp _ (hi c), hqg s]
    · refine ⟨(univ.image fun c => ({emb (.gate p k c)} : Finset S)) ∪
        (univ.image fun c => ({emb (.meas p k c)} : Finset S)), fun F hF => ?_,
        fun G hG => ?_, ?_⟩
      · obtain ⟨c, h | h⟩ := mem_Rstep.mp hF
        · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)),
            Finset.singleton_subset_iff.mpr h⟩
        · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)),
            Finset.singleton_subset_iff.mpr h⟩
      · rcases Finset.mem_union.mp hG with h | h
        · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
          exact Finset.singleton_subset_iff.mpr
            (mem_St.mpr ⟨_, hg c, mem_stepLocs.mpr ⟨c, Or.inl rfl⟩, rfl⟩)
        · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
          exact Finset.singleton_subset_iff.mpr
            (mem_St.mpr ⟨_, hm c, mem_stepLocs.mpr ⟨c, Or.inr (Or.inl rfl)⟩, rfl⟩)
      · refine (L2_weight_union hw0 _ _).trans ?_
        have h1 := (weight_singletons_le hw0 (univ : Finset (Fin 7))
          (fun c => emb (.gate p k c))).trans
          (Finset.sum_le_sum fun c _ => hwp _ (hg c))
        have h2 := (weight_singletons_le hw0 (univ : Finset (Fin 7))
          (fun c => emb (.meas p k c))).trans
          (Finset.sum_le_sum fun c _ => hwp _ (hm c))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
        push_cast at h1 h2
        linarith

/-- **`GoodN` at the root.** -/
theorem good (t : T7) {w : S → ℝ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ ℓ ∈ locs t [], w (emb ℓ) ≤ p0) (hinj : Set.InjOn emb (locs t [] : Set Loc))
    (hW : WminOK kind t) (hN : NumsOK kind p0 t) : GoodN (physT kind emb adv t) w t [] :=
  good_at kind emb adv t hp0 hw0 hwp hinj t [] rfl (Finset.Subset.refl _) hW hN

/-! ## 3. `A_base` -/

/-- **Distinct addresses have disjoint sources** (from injectivity of the embedding). -/
theorem base_disj (t : T7) (hinj : Set.InjOn emb (locs t [] : Set Loc)) :
    ∀ a b : Addr, a ≠ b →
      Disjoint ((physT kind emb adv t).base a) ((physT kind emb adv t).base b) := by
  have inj : ∀ {ℓ ℓ'}, ℓ ∈ locs t [] → ℓ' ∈ locs t [] → emb ℓ = emb ℓ' → ℓ = ℓ' :=
    fun h h' e => hinj (Finset.mem_coe.mpr h) (Finset.mem_coe.mpr h') e
  intro a b hab
  rw [Finset.disjoint_left]
  intro y ha hb
  cases a with
  | leafA p =>
    cases b with
    | leafA q =>
      obtain ⟨ℓ, hℓ, ⟨j, rfl⟩, rfl⟩ := mem_leafSrc.mp ha
      obtain ⟨ℓ', hℓ', ⟨j', rfl⟩, he⟩ := mem_leafSrc.mp hb
      have := inj hℓ' hℓ he
      cases this
      exact hab rfl
    | stepA q k =>
      obtain ⟨ℓ, hℓ, ⟨j, rfl⟩, rfl⟩ := mem_leafSrc.mp ha
      obtain ⟨ℓ', hℓ', h', he⟩ := mem_St.mp hb
      have := inj hℓ' hℓ he
      subst this
      obtain ⟨c, h | h | h⟩ := mem_stepLocs.mp h' <;> cases h
  | stepA p k =>
    cases b with
    | leafA q =>
      obtain ⟨ℓ, hℓ, h, rfl⟩ := mem_St.mp ha
      obtain ⟨ℓ', hℓ', ⟨j, rfl⟩, he⟩ := mem_leafSrc.mp hb
      have := inj hℓ' hℓ he
      subst this
      obtain ⟨c, h | h | h⟩ := mem_stepLocs.mp h <;> cases h
    | stepA q k' =>
      obtain ⟨ℓ, hℓ, h, rfl⟩ := mem_St.mp ha
      obtain ⟨ℓ', hℓ', h', he⟩ := mem_St.mp hb
      have := inj hℓ' hℓ he
      subst this
      obtain ⟨c, h | h | h⟩ := mem_stepLocs.mp h <;>
        obtain ⟨c', h' | h' | h'⟩ := mem_stepLocs.mp h' <;> subst h <;> cases h' <;> exact hab rfl

/-! ## 4. The stage-8 trees: `AdmN`, `WminOK`, `NumsOK` -/

lemma rho_cast (tp : ParamsQ) (x : Bool) (l r : NTreeQ) :
    nodeRho tp.toR x (numsN (l.toN (Fin 7))) (numsN (r.toN (Fin 7))) =
      (nodeRhoQ 7 tp x (numsNQ 7 l) (numsNQ 7 r) : ℝ) := by
  have hl := CardForms.rep_numsN (C := Fin 7) l
  have hr := CardForms.rep_numsN (C := Fin 7) r
  unfold nodeRho nodeRhoQ
  rw [hl.1, hr.1]
  exact (CardForms.rhoN_eq (hl.2 x) (hr.2 x) _ _ _).trans (by rw [Fintype.card_fin])

lemma admN_node (x : Bool) (tp : ParamsQ) (l r : NTreeQ) (hl : AdmN (l.toN (Fin 7)))
    (hr : AdmN (r.toN (Fin 7))) (h1 : 0 ≤ tp.qm) (h2 : ∀ s, 0 ≤ tp.qg s) (h3 : 0 ≤ tp.rhoStep)
    (h4 : nodeRhoQ 7 tp x (numsNQ 7 l) (numsNQ 7 r) < 1) :
    AdmN ((NTreeQ.node x tp l r).toN (Fin 7)) := by
  show AdmN (NTree.node x tp.toR (l.toN (Fin 7)) (r.toN (Fin 7)))
  refine ⟨hl, hr, ?_, fun s => ?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ (tp.qm : ℝ); exact_mod_cast h1
  · show (0 : ℝ) ≤ (tp.qg s : ℝ); exact_mod_cast h2 s
  · show (0 : ℝ) ≤ (tp.rhoStep : ℝ); exact_mod_cast h3
  · rw [rho_cast]; exact_mod_cast h4

lemma admN_leafZ : AdmN (Steane.leafZQ.toN (Fin 7)) := by
  refine ⟨fun s => ?_, fun s A => ?_⟩ <;> cases s <;>
    simp [Steane.leafZQ, NTreeQ.toN, Steane.pQ] <;> try positivity

lemma admN_leafP : AdmN (Steane.leafPQ.toN (Fin 7)) := by
  refine ⟨fun s => ?_, fun s A => ?_⟩ <;> cases s <;>
    simp [Steane.leafPQ, NTreeQ.toN, Steane.pQ] <;> try positivity

theorem rho_zero_low : nodeRhoQ 7 (Steane.tpQ 4) false (numsNQ 7 Steane.leafZQ)
    (numsNQ 7 Steane.leafZQ) < 1 := by decide +kernel
theorem rho_zero_root : nodeRhoQ 7 (Steane.tpQ 3) true
    (numsNQ 7 (.node false (Steane.tpQ 4) Steane.leafZQ Steane.leafZQ))
    (numsNQ 7 (.node false (Steane.tpQ 4) Steane.leafZQ Steane.leafZQ)) < 1 := by decide +kernel
theorem rho_plus_low : nodeRhoQ 7 (Steane.tpQ 4) true (numsNQ 7 Steane.leafPQ)
    (numsNQ 7 Steane.leafPQ) < 1 := by decide +kernel
theorem rho_plus_root : nodeRhoQ 7 (Steane.tpQ 3) false
    (numsNQ 7 (.node true (Steane.tpQ 4) Steane.leafPQ Steane.leafPQ))
    (numsNQ 7 (.node true (Steane.tpQ 4) Steane.leafPQ Steane.leafPQ)) < 1 := by decide +kernel

lemma tpQ_nonneg (wmin : ℕ) : 0 ≤ (Steane.tpQ wmin).qm ∧ (∀ s, 0 ≤ (Steane.tpQ wmin).qg s) ∧
    0 ≤ (Steane.tpQ wmin).rhoStep := by
  refine ⟨?_, fun s => ?_, ?_⟩ <;> simp [Steane.tpQ, Steane.pQ] <;> try positivity

/-- **`AdmN zeroT`** (nonnegativity and `ρ < 1` at every node), proved exactly. -/
theorem admN_zeroT : AdmN Steane.zeroT := by
  rw [Steane.zeroT_eq]
  obtain ⟨a3, b3, c3⟩ := tpQ_nonneg 3
  obtain ⟨a4, b4, c4⟩ := tpQ_nonneg 4
  have hlow := admN_node false (Steane.tpQ 4) _ _ admN_leafZ admN_leafZ a4 b4 c4 rho_zero_low
  exact admN_node true (Steane.tpQ 3) _ _ hlow hlow a3 b3 c3 rho_zero_root

/-- **`AdmN plusT`**. -/
theorem admN_plusT : AdmN Steane.plusT := by
  rw [Steane.plusT_eq]
  obtain ⟨a3, b3, c3⟩ := tpQ_nonneg 3
  obtain ⟨a4, b4, c4⟩ := tpQ_nonneg 4
  have hlow := admN_node true (Steane.tpQ 4) _ _ admN_leafP admN_leafP a4 b4 c4 rho_plus_low
  exact admN_node false (Steane.tpQ 3) _ _ hlow hlow a3 b3 c3 rho_plus_root

/-- the inner tree of kind `kind` (`false` = |0>, `true` = |+>) -/
noncomputable def treeOf (kind : Bool) : T7 := if kind then Steane.plusT else Steane.zeroT

theorem admN_treeOf (kind : Bool) : AdmN (treeOf kind) := by
  cases kind
  · exact admN_zeroT
  · exact admN_plusT

/-- the counts of the classification table, as `Finset` cardinalities -/
theorem counts :
    junkCount false false = 6 ∧ junkCount false true = 5 ∧ junkCount true false = 5 ∧
    junkCount true true = 6 ∧ (∀ c, locCount false false c ≤ 2) ∧ (∀ c, locCount false true c ≤ 3) ∧
    (∀ c, locCount true false c ≤ 3) ∧ (∀ c, locCount true true c ≤ 2) := by
  unfold junkCount locCount; decide +kernel

theorem wminOK_treeOf (kind : Bool) : WminOK kind (treeOf kind) := by
  cases kind
  · exact ⟨le_refl 3, ⟨le_refl 4, trivial, trivial⟩, ⟨le_refl 4, trivial, trivial⟩⟩
  · exact ⟨le_refl 3, ⟨le_refl 4, trivial, trivial⟩, ⟨le_refl 4, trivial, trivial⟩⟩

lemma p_nonneg : (0 : ℝ) ≤ Steane.p := by unfold Steane.p; positivity

lemma prod_loc_le {m : ℕ} {f : Fin 7 → ℕ} (hf : ∀ c, f c ≤ m) (A : Finset (Fin 7)) :
    ∏ c ∈ A, ((f c : ℝ) * Steane.p) ≤ ((m : ℝ) * Steane.p) ^ A.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun c _ => mul_nonneg (Nat.cast_nonneg _) p_nonneg) fun c _ => ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf c) p_nonneg

theorem numsOK_treeOf (kind : Bool) : NumsOK kind Steane.p (treeOf kind) := by
  obtain ⟨j1, j2, j3, j4, l1, l2, l3, l4⟩ := counts
  have hnode : ∀ wmin : ℕ, 2 * Steane.p ≤ (Steane.tpR wmin).qm ∧
      (∀ s, 2 * Steane.p ≤ (Steane.tpR wmin).qg s) ∧ 14 * Steane.p ≤ (Steane.tpR wmin).rhoStep :=
    fun _ => ⟨le_refl _, fun _ => le_refl _, le_refl _⟩
  cases kind
  · have hleaf : NumsOK false Steane.p Steane.leafZ := by
      intro s
      cases s
      · refine ⟨by rw [j1]; norm_num [Steane.leafZ], fun A _ => ?_⟩
        simpa [Steane.leafZ] using prod_loc_le l1 A
      · refine ⟨by rw [j2]; norm_num [Steane.leafZ], fun A _ => ?_⟩
        simpa [Steane.leafZ] using prod_loc_le l2 A
    obtain ⟨a3, b3, c3⟩ := hnode 3
    obtain ⟨a4, b4, c4⟩ := hnode 4
    exact ⟨a3, b3, c3, ⟨a4, b4, c4, hleaf, hleaf⟩, ⟨a4, b4, c4, hleaf, hleaf⟩⟩
  · have hleaf : NumsOK true Steane.p Steane.leafP := by
      intro s
      cases s
      · refine ⟨by rw [j3]; norm_num [Steane.leafP], fun A _ => ?_⟩
        simpa [Steane.leafP] using prod_loc_le l3 A
      · refine ⟨by rw [j4]; norm_num [Steane.leafP], fun A _ => ?_⟩
        simpa [Steane.leafP] using prod_loc_le l4 A
    obtain ⟨a3, b3, c3⟩ := hnode 3
    obtain ⟨a4, b4, c4⟩ := hnode 4
    exact ⟨a3, b3, c3, ⟨a4, b4, c4, hleaf, hleaf⟩, ⟨a4, b4, c4, hleaf, hleaf⟩⟩

/-! ## 5. The inner ancilla, packaged -/

/-- **The inner ancilla of kind `kind`** (the stage-8 tree `zeroT` or `plusT`, placed in `S`
by `emb`, injective on its locations; weights `0 ≤ w ≤ 10⁻⁶` on its locations): the address
condition, admissibility, `GoodN` (including the acceptance rule, from the semantics), and the
semantic contract of the delivered block in every sector. -/
theorem inner_tree {w : S → ℝ} (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ ℓ ∈ locs (treeOf kind) [], w (emb ℓ) ≤ Steane.p)
    (hinj : Set.InjOn emb (locs (treeOf kind) [] : Set Loc)) :
    (∀ a b : Addr, a ≠ b → Disjoint ((physT kind emb adv (treeOf kind)).base a)
      ((physT kind emb adv (treeOf kind)).base b)) ∧
    AdmN (treeOf kind) ∧
    GoodN (physT kind emb adv (treeOf kind)) w (treeOf kind) [] ∧
    ∀ (F : Finset S) (s : Bool), F ∉ (blkN (physT kind emb adv (treeOf kind)) (treeOf kind) []).1 s →
      ∃ d : Fin 7 → ZMod 2, outT kind emb adv F (treeOf kind) [] s + d ∈ triv kind s ∧
        ∀ i, d i ≠ 0 → F ∈ (blkN (physT kind emb adv (treeOf kind)) (treeOf kind) []).2 s i :=
  ⟨base_disj kind emb adv _ hinj, admN_treeOf kind,
    good kind emb adv _ p_nonneg hw0 hwp hinj (wminOK_treeOf kind) (numsOK_treeOf kind),
    fun F s => sound_root kind emb adv _ (wminOK_treeOf kind) F s⟩

end FactoryInner

#print axioms FactoryInner.good
#print axioms FactoryInner.base_disj
#print axioms FactoryInner.admN_zeroT
#print axioms FactoryInner.admN_plusT
#print axioms FactoryInner.inner_tree

end FTQC
