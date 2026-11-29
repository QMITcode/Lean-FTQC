/-
Stage 10A: the outer trees at the PHYSICAL level with the sharing of the real outer check
circuit (parallel to `goodTG_of_goodCG`, `outer_tree_physG` of stage 7).

`OConeR` is `OCone` plus the column-local step sources `St0c p k c` (e.g. the transversal CX
of column `c` in attempt `k` of the check at `p`). `GoodCR` is `GoodCG` with:
* (R5, leaf) the cones of the leaf's LAST-dirt events of column `c` lie in
  `leafT p ∪ leafL p c` (they may use the leaf's first-round sources, which lie in `leafT` and
  in the cones of junk events), instead of `leafL p c`; and the cones of the leaf's old- and
  last-dirt events are COLUMN-LOCAL: for `c ≠ c'` the cones of column `c` (old or last) avoid
  those of column `c'`.
* (R3, measurement) the cones of the partner-measurement events of column `c` lie in
  `St0 p k ∪ lastT(survivor) c ∪ lastT(partner) c`, and avoid `St0c p k c'` for `c' ≠ c`;
* (R4, correction) the cones of the survivor-correction events of EITHER sector at column `c`
  lie in `Src p k c ∪ lastT(survivor) c ∪ lastT(partner) c ∪ St0c p k c`, and the cones of
  distinct columns are disjoint (stage 7 derived this from `Src` addresses);
* (rejection) the cones of the rejecting events lie anywhere in the attempt's old region
  `oldR = oldT(surv) ∪ lastT(surv)(C) ∪ (oldT(partner) ∪ lastT(partner)(C)) ∪ St0`;
* `St0c p k c ⊆ St0 p k`.
Everything else (weights, column moments, acceptance rule, the address condition) is as in
stage 7. `goodCR_of_goodCG` shows that the new hypotheses are implied by the old ones
(with `St0c = ∅`), so this is a relaxation; the numbers are unchanged (`numsTG`).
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
import FTQC.Columns.OuterConeG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Shared Closure

/-- The inner events and regions of one outer tree, with column-local step sources. -/
structure OConeR (S ι C : Type*) extends OCone S ι C where
  St0c : TPos → ℕ → C → Finset S

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]
  {ι : Type*}

/-- The cone hypotheses of an outer tree with R3, R4, R5 and the general rejection support
(see the file header). -/
def GoodCR (oc : OConeR S ι C) (ev : ι → Finset (Finset S)) (reg : ι → Finset S)
    (v : ι → ℝ) : TTreeG C → TPos → Prop
  | .leaf pi mu, p =>
      (∀ s, ∑ e ∈ oc.leafJE p s, v e ≤ pi s) ∧
      (∀ s, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
        colMu v (oc.leafDoE p s) A * colMu v (oc.leafDlE p s) A' ≤ mu s A A') ∧
      (∀ s, ∀ e ∈ oc.leafJE p s, reg e ⊆ oc.leafT p) ∧
      (∀ s c, ∀ e ∈ oc.leafDoE p s c, reg e ⊆ oc.leafT p) ∧
      (∀ s c, ∀ e ∈ oc.leafDlE p s c, reg e ⊆ oc.leafT p ∪ oc.leafL p c) ∧
      (∀ s c c', c ≠ c' → Disjoint ((oc.leafDoE p s c).biUnion reg ∪
        (oc.leafDlE p s c).biUnion reg)
        ((oc.leafDoE p s c').biUnion reg ∪ (oc.leafDlE p s c').biUnion reg))
  | .node x np l r, p => ∀ k < np.K,
      GoodCR oc ev reg v l ((false, k) :: p) ∧ GoodCR oc ev reg v r ((true, k) :: p) ∧
      (∀ c, oc.St0c p k c ⊆ oc.St0 p k) ∧
      (∀ c, ∀ e ∈ oc.measE p k c, reg e ⊆ oc.St0 p k ∪
        lastT (oc.toOCone.ph ev) l.forget ((false, k) :: p) c ∪
        lastT (oc.toOCone.ph ev) r.forget ((true, k) :: p) c) ∧
      (∀ c c', c ≠ c' → ∀ e ∈ oc.measE p k c, Disjoint (reg e) (oc.St0c p k c')) ∧
      (∀ c c', c ≠ c' → Disjoint ((oc.measE p k c).biUnion reg)
        ((oc.measE p k c').biUnion reg)) ∧
      (∀ A : Finset C, A.Nonempty → colMu v (oc.measE p k) A ≤ np.gm A) ∧
      (∀ s c, ∀ e ∈ oc.freshE p k s c, reg e ⊆ freshR (oc.Src p k)
        (lastT (oc.toOCone.ph ev) l.forget ((false, k) :: p))
        (lastT (oc.toOCone.ph ev) r.forget ((true, k) :: p)) (oc.St0c p k) c) ∧
      (∀ s c c', c ≠ c' → Disjoint ((oc.freshE p k s c).biUnion reg)
        ((oc.freshE p k s c').biUnion reg)) ∧
      (∀ s, ∀ A : Finset C, A.Nonempty → colMu v (oc.freshE p k s) A ≤ np.gf s A) ∧
      (∀ e ∈ oc.rejE p k, reg e ⊆ attOld (oc.toOCone.ph ev) l.forget r.forget p k) ∧
      (∑ e ∈ oc.rejE p k, v e ≤ np.rhoStep) ∧
      (∀ F ∈ oc.R p k, F ∈ (blkT (oc.toOCone.ph ev) l.forget ((false, k) :: p)).1 x ∨
        F ∈ (blkT (oc.toOCone.ph ev) r.forget ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkT (oc.toOCone.ph ev) l.forget ((false, k) :: p)).2.1 x c ∪
          (blkT (oc.toOCone.ph ev) l.forget ((false, k) :: p)).2.2 x c) ∨
        (∃ c, F ∈ (blkT (oc.toOCone.ph ev) r.forget ((true, k) :: p)).2.1 x c ∪
          (blkT (oc.toOCone.ph ev) r.forget ((true, k) :: p)).2.2 x c) ∨
        F ∈ anyEv ev (oc.rejE p k))

/-- R5 at a leaf: column-local old and last cones give the joint (old, last) contract on
`(leafT, leafL)`, although the last cones may use `leafT`. -/
theorem leaf_contractR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v)
    {T : Finset S} {L : C → Finset S} {JE : Finset ι} {DoE DlE : C → Finset ι} {pi : ℝ}
    {mu : Finset C → Finset C → ℝ}
    (hpi : ∑ e ∈ JE, v e ≤ pi)
    (hmu : ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
      colMu v DoE A * colMu v DlE A' ≤ mu A A')
    (hJ : ∀ e ∈ JE, reg e ⊆ T) (hDo : ∀ c, ∀ e ∈ DoE c, reg e ⊆ T)
    (hDl : ∀ c, ∀ e ∈ DlE c, reg e ⊆ T ∪ L c)
    (hcol : ∀ c c', c ≠ c' → Disjoint ((DoE c).biUnion reg ∪ (DlE c).biUnion reg)
      ((DoE c').biUnion reg ∪ (DlE c').biUnion reg)) :
    Contract2 w T L (anyEv ev JE) (fun c => anyEv ev (DoE c)) (fun c => anyEv ev (DlE c)) pi
      mu := by
  classical
  have sO : ∀ c, (DoE c).biUnion reg ⊆ (DoE c).biUnion reg ∪ (DlE c).biUnion reg := fun c =>
    Finset.subset_union_left
  have sL : ∀ c, (DlE c).biUnion reg ⊆ (DoE c).biUnion reg ∪ (DlE c).biUnion reg := fun c =>
    Finset.subset_union_right
  refine ⟨?_, fun A A' hd hn => ?_⟩
  · obtain ⟨GG, cv, sG, wG⟩ := any_cover hw hc JE
    exact ⟨GG, cv, fun G hG => (sG G hG).trans (Finset.biUnion_subset.mpr hJ), wG.trans hpi⟩
  · obtain ⟨G1, c1, s1, w1⟩ := col_cover hw hc DoE (fun c => (DoE c).biUnion reg)
      (fun c e he => Finset.subset_biUnion_of_mem reg he)
      (fun c c' h => Finset.disjoint_of_subset_left (sO c)
        (Finset.disjoint_of_subset_right (sO c') (hcol c c' h))) A
    obtain ⟨G2, c2, s2, w2⟩ := col_cover hw hc DlE (fun c => (DlE c).biUnion reg)
      (fun c e he => Finset.subset_biUnion_of_mem reg he)
      (fun c c' h => Finset.disjoint_of_subset_left (sL c)
        (Finset.disjoint_of_subset_right (sL c') (hcol c c' h))) A'
    have hdisj : Disjoint (A.biUnion fun c => (DoE c).biUnion reg)
        (A'.biUnion fun c => (DlE c).biUnion reg) := by
      rw [Finset.disjoint_biUnion_left]
      intro c hc0
      rw [Finset.disjoint_biUnion_right]
      intro c' hc'
      have hcc : c ≠ c' := fun e => Finset.disjoint_left.mp hd hc0 (e ▸ hc')
      exact Finset.disjoint_of_subset_left (sO c)
        (Finset.disjoint_of_subset_right (sL c') (hcol c c' hcc))
    refine ⟨pairFam G1 G2, fun F hF => ?_, fun G hG => ?_,
      (weight_pairFam_le hw s1 s2 hdisj w1 w2).trans (hmu A A' hd hn)⟩
    · obtain ⟨-, h1, h2⟩ := mem_jointEv.mp hF
      exact cover_inter c1 c2 F (Finset.mem_inter.mpr
        ⟨mem_momEv.mpr ⟨fun h => by simp at h, h1⟩,
          mem_momEv.mpr ⟨fun h => by simp at h, h2⟩⟩)
    · obtain ⟨H1, h1, H2, h2, rfl⟩ := mem_pairFam.mp hG
      refine Finset.union_subset ((s1 H1 h1).trans ?_) ((s2 H2 h2).trans ?_)
      · exact Finset.biUnion_subset.mpr fun c _ => (Finset.biUnion_subset.mpr (hDo c)).trans
          Finset.subset_union_left
      · intro y hy
        obtain ⟨c, hcA, hy⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_union.mp (hDl c e he hy) with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hcA, h⟩)

/-- The cone hypotheses give the hypotheses `GoodTR` of the R3+R4 two-sector tree theorem on
physical sources. (No region hypothesis is needed for this step.) -/
theorem goodTR_of_goodCR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v) (oc : OConeR S ι C) :
    ∀ (t : TTreeG C) (p : TPos), GoodCR oc ev reg v t p →
      GoodTR (oc.toOCone.ph ev) oc.St0c w t p := by
  classical
  intro t
  induction t with
  | leaf pi mu =>
    intro p hg s
    obtain ⟨hpi, hmu, hJ, hDo, hDl, hcol⟩ := hg
    exact leaf_contractR hw hc (hpi s) (hmu s) (hJ s) (hDo s) (hDl s) (hcol s)
  | node x np l r ihl ihr =>
    intro p hg k hk
    obtain ⟨hl, hr, hsc, hMsub, hMloc, hMdis, hMw, hFsub, hFdis, hFw, hRsub, hRw, hacc⟩ :=
      hg k hk
    refine ⟨ihl _ hl, ihr _ hr, hsc, fun A hA => ?_, fun s A hA => ?_, ?_, hacc⟩
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.measE p k)
        (fun c => (oc.measE p k c).biUnion reg)
        (fun c e he => Finset.subset_biUnion_of_mem reg he) hMdis A
      refine ⟨GG, cv, fun G hG => (sG G hG).trans ?_, wG.trans (hMw A hA)⟩
      intro y hy
      obtain ⟨c, hc', hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp hy
      unfold mRegR
      rcases Finset.mem_union.mp (hMsub c e he hy) with h | h
      · rcases Finset.mem_union.mp h with h | h
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, ?_⟩))
          intro h'
          obtain ⟨c', hc'A, hyc'⟩ := Finset.mem_biUnion.mp h'
          have hcc : c ≠ c' := fun e' => (Finset.mem_sdiff.mp hc'A).2 (e' ▸ hc')
          exact Finset.disjoint_left.mp (hMloc c c' hcc e he) hy hyc'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c, hc', h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc', h⟩)
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.freshE p k s)
        (fun c => (oc.freshE p k s c).biUnion reg)
        (fun c e he => Finset.subset_biUnion_of_mem reg he) (hFdis s) A
      refine ⟨GG, cv, fun G hG => (sG G hG).trans ?_, wG.trans (hFw s A hA)⟩
      exact Finset.biUnion_subset.mpr fun c hc0 =>
        (Finset.biUnion_subset.mpr (hFsub s c)).trans (Finset.subset_biUnion_of_mem _ hc0)
    · obtain ⟨GG, cv, sG, wG⟩ := any_cover hw hc (oc.rejE p k)
      exact ⟨GG, cv, fun G hG => (sG G hG).trans (Finset.biUnion_subset.mpr hRsub),
        wG.trans hRw⟩

/-- R3 + R4 + R5 + rejection, the delivered outer ancilla at the physical level (parallel to
`outer_tree_physG`): joint contract with the numbers `numsTG`, and the local contract of its
whole dirt with moments `wholeMu`. -/
theorem outer_tree_physR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v)
    (oc : OConeR S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b →
      Disjoint ((oc.toOCone.ph ev).base a) ((oc.toOCone.ph ev).base b))
    (t : TTreeG C) (p : TPos) (hadm : AdmTG t) (hg : GoodCR oc ev reg v t p) (s : Bool) :
    Contract2 w (oldT (oc.toOCone.ph ev) t.forget p) (lastT (oc.toOCone.ph ev) t.forget p)
      ((blkT (oc.toOCone.ph ev) t.forget p).1 s) ((blkT (oc.toOCone.ph ev) t.forget p).2.1 s)
      ((blkT (oc.toOCone.ph ev) t.forget p).2.2 s) ((numsTG t).1 s) ((numsTG t).2 s) ∧
    LContract w (oldT (oc.toOCone.ph ev) t.forget p) (lastT (oc.toOCone.ph ev) t.forget p)
      ((blkT (oc.toOCone.ph ev) t.forget p).1 s)
      (fun c => (blkT (oc.toOCone.ph ev) t.forget p).2.1 s c ∪
        (blkT (oc.toOCone.ph ev) t.forget p).2.2 s c)
      ((numsTG t).1 s) (wholeMu ((numsTG t).2 s)) := by
  have h := tree_contract_two_addrR hw (oc.toOCone.ph ev) oc.St0c hbase t p hadm
    (goodTR_of_goodCR hw hc oc t p hg) s
  exact ⟨h, lc_of_c2 hw h⟩

/-- The relaxation: stage 7's cone hypotheses `GoodCG` imply the new ones `GoodCR` with no
column-local step sources (given the address condition). -/
theorem goodCR_of_goodCG {ev : ι → Finset (Finset S)} {reg : ι → Finset S} {v : ι → ℝ}
    (oc : OCone S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint ((oc.ph ev).base a) ((oc.ph ev).base b)) :
    ∀ (t : TTreeG C) (p : TPos), GoodCG oc ev reg v t p →
      GoodCR ⟨oc, fun _ _ _ => ∅⟩ ev reg v t p := by
  classical
  intro t
  induction t with
  | leaf pi mu =>
    intro p hg
    obtain ⟨hpi, hmu, hJ, hDo, hDod, hDl⟩ := hg
    refine ⟨hpi, hmu, hJ, hDo, fun s c e he => (hDl s c e he).trans Finset.subset_union_right,
      fun s c c' hcc => ?_⟩
    have hOL : ∀ c'', Disjoint (oc.leafT p) (oc.leafL p c'') := fun c'' =>
      hbase (.leafO p) (.leafL p c'') (by intro h; cases h)
    have hLL : Disjoint (oc.leafL p c) (oc.leafL p c') :=
      hbase (.leafL p c) (.leafL p c') (fun h => hcc (SAddr.leafL.inj h).2)
    have sO : ∀ c'', (oc.leafDoE p s c'').biUnion reg ⊆ oc.leafT p := fun c'' =>
      Finset.biUnion_subset.mpr (hDo s c'')
    have sL : ∀ c'', (oc.leafDlE p s c'').biUnion reg ⊆ oc.leafL p c'' := fun c'' =>
      Finset.biUnion_subset.mpr (hDl s c'')
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨hDod s c c' hcc, Finset.disjoint_of_subset_left (sO c)
        (Finset.disjoint_of_subset_right (sL c') (hOL c'))⟩,
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left (sL c)
        (Finset.disjoint_of_subset_right (sO c') (hOL c).symm),
        Finset.disjoint_of_subset_left (sL c) (Finset.disjoint_of_subset_right (sL c') hLL)⟩⟩
  | node x np l r ihl ihr =>
    intro p hg k hk
    obtain ⟨hl, hr, hMsub, hMdis, hMw, hFsub, hFw, hRsub, hRw, hacc⟩ := hg k hk
    have hSS : ∀ c c', c ≠ c' → Disjoint (oc.Src p k c) (oc.Src p k c') := fun c c' hcc =>
      hbase (.stepF p k c) (.stepF p k c') (fun h => hcc (SAddr.stepF.inj h).2.2)
    refine ⟨ihl _ hl, ihr _ hr, fun c => Finset.empty_subset _,
      fun c e he => (hMsub c e he).trans Finset.subset_union_left,
      fun c c' _ e _ => Finset.disjoint_empty_right _, hMdis, hMw,
      fun s c e he => (hFsub s c e he).trans (src_sub_freshR c),
      fun s c c' hcc => Finset.disjoint_of_subset_left (Finset.biUnion_subset.mpr (hFsub s c))
        (Finset.disjoint_of_subset_right (Finset.biUnion_subset.mpr (hFsub s c')) (hSS c c' hcc)),
      hFw, fun e he => ?_, hRw, hacc⟩
    intro y hy
    unfold attOld oldR
    rcases Finset.mem_union.mp (hRsub e he hy) with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))

end Columns

#print axioms Columns.leaf_contractR
#print axioms Columns.goodTR_of_goodCR
#print axioms Columns.outer_tree_physR
#print axioms Columns.goodCR_of_goodCG

end FTQC
