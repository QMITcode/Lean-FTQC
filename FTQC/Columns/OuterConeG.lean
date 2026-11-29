/-
Stage 7, R1 + R2 at the physical level of the outer trees (parallel to `goodT_of_goodC`,
`outer_tree_phys` of stage 6).

`GoodCG` is `GoodC` with two changes:
* (R1, replaces G2.5) the cones of the rejecting inner events of attempt `k` at node `p` lie in
  `St0 p k ∪ ⋃_c lastT(survivor copy k) c`, i.e. in the step region or in the survivor's
  latest-step sources at ANY column;
* (R2, replaces the scalar part of G2.6) the column moments of the measurement and correction
  events are dominated by the node's moment functions: `colMu v (measE p k) A ≤ gm A`,
  `colMu v (freshE p k s) A ≤ gf s A` for nonempty `A`. Per-column rates
  `gm = colRate q_m` follow from `Σ_{e∈measE(c)} v e ≤ q_m c` (`colMu_le_colRate`).
Everything else is as in stage 6.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Shared Closure

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]
  {ι : Type*}

/-- The cone hypotheses of an outer tree with R1 and R2 (see the file header). -/
def GoodCG (oc : OCone S ι C) (ev : ι → Finset (Finset S)) (reg : ι → Finset S) (v : ι → ℝ) :
    TTreeG C → TPos → Prop
  | .leaf pi mu, p =>
      (∀ s, ∑ e ∈ oc.leafJE p s, v e ≤ pi s) ∧
      (∀ s, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
        colMu v (oc.leafDoE p s) A * colMu v (oc.leafDlE p s) A' ≤ mu s A A') ∧
      (∀ s, ∀ e ∈ oc.leafJE p s, reg e ⊆ oc.leafT p) ∧
      (∀ s c, ∀ e ∈ oc.leafDoE p s c, reg e ⊆ oc.leafT p) ∧
      (∀ s c c', c ≠ c' → Disjoint ((oc.leafDoE p s c).biUnion reg)
        ((oc.leafDoE p s c').biUnion reg)) ∧
      (∀ s c, ∀ e ∈ oc.leafDlE p s c, reg e ⊆ oc.leafL p c)
  | .node x np l r, p => ∀ k < np.K,
      GoodCG oc ev reg v l ((false, k) :: p) ∧ GoodCG oc ev reg v r ((true, k) :: p) ∧
      (∀ c, ∀ e ∈ oc.measE p k c,
        reg e ⊆ oc.St0 p k ∪ lastT (oc.ph ev) l.forget ((false, k) :: p) c) ∧
      (∀ c c', c ≠ c' → Disjoint ((oc.measE p k c).biUnion reg)
        ((oc.measE p k c').biUnion reg)) ∧
      (∀ A : Finset C, A.Nonempty → colMu v (oc.measE p k) A ≤ np.gm A) ∧
      (∀ s c, ∀ e ∈ oc.freshE p k s c, reg e ⊆ oc.Src p k c) ∧
      (∀ s, ∀ A : Finset C, A.Nonempty → colMu v (oc.freshE p k s) A ≤ np.gf s A) ∧
      (∀ e ∈ oc.rejE p k,
        reg e ⊆ oc.St0 p k ∪ univ.biUnion (lastT (oc.ph ev) l.forget ((false, k) :: p))) ∧
      (∑ e ∈ oc.rejE p k, v e ≤ np.rhoStep) ∧
      (∀ F ∈ oc.R p k, F ∈ (blkT (oc.ph ev) l.forget ((false, k) :: p)).1 x ∨
        F ∈ (blkT (oc.ph ev) r.forget ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkT (oc.ph ev) l.forget ((false, k) :: p)).2.1 x c ∪
          (blkT (oc.ph ev) l.forget ((false, k) :: p)).2.2 x c) ∨
        (∃ c, F ∈ (blkT (oc.ph ev) r.forget ((true, k) :: p)).2.1 x c ∪
          (blkT (oc.ph ev) r.forget ((true, k) :: p)).2.2 x c) ∨
        F ∈ anyEv ev (oc.rejE p k))

/-- Per-column rates: column sums dominated by `q c` give the product moment. -/
lemma colMu_le_colRate {v : ι → ℝ} (hv : ∀ e, 0 ≤ v e) {E : C → Finset ι} {q : C → ℝ}
    (h : ∀ c, ∑ e ∈ E c, v e ≤ q c) (A : Finset C) : colMu v E A ≤ colRate q A :=
  Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun e _ => hv e) (fun c _ => h c)

/-- The cone hypotheses give the hypotheses `GoodTG` of the R1+R2 two-sector tree theorem on
physical sources. -/
theorem goodTG_of_goodCG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v)
    (oc : OCone S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint ((oc.ph ev).base a) ((oc.ph ev).base b)) :
    ∀ (t : TTreeG C) (p : TPos), GoodCG oc ev reg v t p → GoodTG (oc.ph ev) w t p := by
  classical
  intro t
  induction t with
  | leaf pi mu =>
    intro p hg s
    obtain ⟨hpi, hmu, hJ, hDo, hDod, hDl⟩ := hg
    have hLL : ∀ c c', c ≠ c' → Disjoint (oc.leafL p c) (oc.leafL p c') := fun c c' hcc =>
      hbase (.leafL p c) (.leafL p c') (fun h => hcc (SAddr.leafL.inj h).2)
    refine ⟨?_, fun A A' hd hn => ?_⟩
    · obtain ⟨GG, cv, sG, wG⟩ := any_cover hw hc (oc.leafJE p s)
      exact ⟨GG, cv, fun G hG => (sG G hG).trans (Finset.biUnion_subset.mpr (hJ s)),
        wG.trans (hpi s)⟩
    · obtain ⟨G1, c1, s1, w1⟩ := col_cover hw hc (oc.leafDoE p s)
        (fun c => (oc.leafDoE p s c).biUnion reg)
        (fun c e he => Finset.subset_biUnion_of_mem reg he) (hDod s) A
      obtain ⟨G2, c2, s2, w2⟩ := col_cover hw hc (oc.leafDlE p s) (oc.leafL p) (hDl s) hLL A'
      have s1' : ∀ G ∈ G1, G ⊆ oc.leafT p := fun G hG => (s1 G hG).trans
        (Finset.biUnion_subset.mpr fun c _ => Finset.biUnion_subset.mpr fun e he => hDo s c e he)
      have hdisj : Disjoint (oc.leafT p) (A'.biUnion (oc.leafL p)) :=
        disj_biUnion_of (fun c => hbase (.leafO p) (.leafL p c) (by intro h; cases h)) A'
      refine ⟨pairFam G1 G2, fun F hF => ?_, pairFam_subset s1' s2,
        (weight_pairFam_le hw s1' s2 hdisj w1 w2).trans (hmu s A A' hd hn)⟩
      obtain ⟨-, h1, h2⟩ := mem_jointEv.mp hF
      exact cover_inter c1 c2 F (Finset.mem_inter.mpr
        ⟨mem_momEv.mpr ⟨fun h => by simp at h, h1⟩, mem_momEv.mpr ⟨fun h => by simp at h, h2⟩⟩)
  | node x np l r ihl ihr =>
    intro p hg k hk
    obtain ⟨hl, hr, hMsub, hMdis, hMw, hFsub, hFw, hRsub, hRw, hacc⟩ := hg k hk
    have hSS : ∀ c c', c ≠ c' → Disjoint (oc.Src p k c) (oc.Src p k c') := fun c c' hcc =>
      hbase (.stepF p k c) (.stepF p k c') (fun h => hcc (SAddr.stepF.inj h).2.2)
    refine ⟨ihl _ hl, ihr _ hr, fun A hA => ?_, fun s A hA => ?_, ?_, hacc⟩
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.measE p k)
        (fun c => (oc.measE p k c).biUnion reg)
        (fun c e he => Finset.subset_biUnion_of_mem reg he) hMdis A
      refine ⟨GG, cv, fun G hG => (sG G hG).trans ?_, wG.trans (hMw A hA)⟩
      intro y hy
      obtain ⟨c, hc', hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp hy
      rcases Finset.mem_union.mp (hMsub c e he hy) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc', h⟩)
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.freshE p k s) (oc.Src p k) (hFsub s) hSS A
      exact ⟨GG, cv, sG, wG.trans (hFw s A hA)⟩
    · obtain ⟨GG, cv, sG, wG⟩ := any_cover hw hc (oc.rejE p k)
      exact ⟨GG, cv, fun G hG => (sG G hG).trans (Finset.biUnion_subset.mpr hRsub),
        wG.trans hRw⟩

/-- R1 + R2, the delivered outer ancilla at the physical level (parallel to
`outer_tree_phys`): joint contract with the numbers `numsTG`, and the local contract of its
whole dirt with moments `wholeMu`. -/
theorem outer_tree_physG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v)
    (oc : OCone S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint ((oc.ph ev).base a) ((oc.ph ev).base b))
    (t : TTreeG C) (p : TPos) (hadm : AdmTG t) (hg : GoodCG oc ev reg v t p) (s : Bool) :
    Contract2 w (oldT (oc.ph ev) t.forget p) (lastT (oc.ph ev) t.forget p)
      ((blkT (oc.ph ev) t.forget p).1 s) ((blkT (oc.ph ev) t.forget p).2.1 s)
      ((blkT (oc.ph ev) t.forget p).2.2 s) ((numsTG t).1 s) ((numsTG t).2 s) ∧
    LContract w (oldT (oc.ph ev) t.forget p) (lastT (oc.ph ev) t.forget p)
      ((blkT (oc.ph ev) t.forget p).1 s)
      (fun c => (blkT (oc.ph ev) t.forget p).2.1 s c ∪ (blkT (oc.ph ev) t.forget p).2.2 s c)
      ((numsTG t).1 s) (wholeMu ((numsTG t).2 s)) := by
  have h := tree_contract_two_addrG hw (oc.ph ev) hbase t p hadm
    (goodTG_of_goodCG hw hc oc hbase t p hg) s
  exact ⟨h, lc_of_c2 hw h⟩

end Columns

#print axioms Columns.colMu_le_colRate
#print axioms Columns.goodTG_of_goodCG
#print axioms Columns.outer_tree_physG

end FTQC
