/-
Stage 6, G2: outer ancillas at the PHYSICAL level.

The shared-source two-sector tree theorem of stages 4-5 (`tree_contract_two_addr`) is run
directly on the physical sources `S` with weights `w`, with coordinates = outer columns. Its
leaf contracts and step contracts are DERIVED from inner decoding events (generic: an event
`e` has a bad event `ev e`, covered inside its cone `reg e` with weight `≤ v e`, `ConeCov`):
* leaf (raw preparation) at `p`, sector `s`: junk = some event of `leafJE p s` bad; old dirt at
  column `c` = some event of `leafDoE p s c` bad; last dirt at `c` = some event of
  `leafDlE p s c` bad;
* step of attempt `k` at node `p`: fresh dirt of sector `s` at column `c` = some survivor
  correction event of `freshE p k s c` bad; partner-side step dirt at `c` = some partner
  measurement event of `measE p k c` bad; rejecting step event = some event of `rejE p k` bad.
Inside a column the events are alternatives (union, weights add); across columns products.
The regions `leafT`, `leafL`, `St0`, `Src` of the tree are given sets of physical sources
that must contain the cones of the events assigned to them, and distinct addresses must have
disjoint regions (the address condition of stage 5).

Built on stages 1-5 and `Columns.lean`, all unchanged.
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

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Shared Closure

/-- The inner decoding events and regions of one outer purification tree. -/
structure OCone (S ι C : Type*) where
  leafT : TPos → Finset S
  leafL : TPos → C → Finset S
  St0 : TPos → ℕ → Finset S
  Src : TPos → ℕ → C → Finset S
  leafJE : TPos → Bool → Finset ι
  leafDoE : TPos → Bool → C → Finset ι
  leafDlE : TPos → Bool → C → Finset ι
  measE : TPos → ℕ → C → Finset ι
  freshE : TPos → ℕ → Bool → C → Finset ι
  rejE : TPos → ℕ → Finset ι
  R : TPos → ℕ → Finset (Finset S)

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]
  {ι : Type*}

/-- The physical realization of the tree defined by the inner events. -/
def OCone.ph (oc : OCone S ι C) (ev : ι → Finset (Finset S)) : TPhys S C where
  leafJ p s := anyEv ev (oc.leafJE p s)
  leafDo p s c := anyEv ev (oc.leafDoE p s c)
  leafDl p s c := anyEv ev (oc.leafDlE p s c)
  leafT := oc.leafT
  leafL := oc.leafL
  St0 := oc.St0
  Src := oc.Src
  M p k c := anyEv ev (oc.measE p k c)
  f p k s c := anyEv ev (oc.freshE p k s c)
  R := oc.R
  Rstep p k := anyEv ev (oc.rejE p k)

/-- The hypotheses on the inner events of the tree, at every instance.
Leaf `p`: the leaf numbers dominate the event sums; the junk and old-dirt cones lie in
`leafT p`; the old-dirt cones of distinct columns are disjoint; the last-dirt cones of column
`c` lie in `leafL p c`.
Node `p`, attempt `k`: the partner-measurement cones of column `c` lie in `St0 ∪` (survivor
copy's latest-step sources at `c`), and are disjoint across columns; the survivor-correction
cones of column `c` lie in `Src p k c`; the rejecting cones lie in `St0 p k`; the parameters
`q_m`, `q_g s`, `ρ_step` dominate the column sums; the acceptance rule (as in `GoodT`). -/
def GoodC (oc : OCone S ι C) (ev : ι → Finset (Finset S)) (reg : ι → Finset S) (v : ι → ℝ) :
    TTree C → TPos → Prop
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
      GoodC oc ev reg v l ((false, k) :: p) ∧ GoodC oc ev reg v r ((true, k) :: p) ∧
      (∀ c, ∀ e ∈ oc.measE p k c, reg e ⊆ oc.St0 p k ∪ lastT (oc.ph ev) l ((false, k) :: p) c) ∧
      (∀ c c', c ≠ c' → Disjoint ((oc.measE p k c).biUnion reg)
        ((oc.measE p k c').biUnion reg)) ∧
      (∀ c, ∑ e ∈ oc.measE p k c, v e ≤ np.qm) ∧
      (∀ s c, ∀ e ∈ oc.freshE p k s c, reg e ⊆ oc.Src p k c) ∧
      (∀ s c, ∑ e ∈ oc.freshE p k s c, v e ≤ np.qg s) ∧
      (∀ e ∈ oc.rejE p k, reg e ⊆ oc.St0 p k) ∧
      (∑ e ∈ oc.rejE p k, v e ≤ np.rhoStep) ∧
      (∀ F ∈ oc.R p k, F ∈ (blkT (oc.ph ev) l ((false, k) :: p)).1 x ∨
        F ∈ (blkT (oc.ph ev) r ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkT (oc.ph ev) l ((false, k) :: p)).2.1 x c ∪
          (blkT (oc.ph ev) l ((false, k) :: p)).2.2 x c) ∨
        (∃ c, F ∈ (blkT (oc.ph ev) r ((true, k) :: p)).2.1 x c ∪
          (blkT (oc.ph ev) r ((true, k) :: p)).2.2 x c) ∨
        F ∈ anyEv ev (oc.rejE p k))

lemma colMu_le_pow {v : ι → ℝ} (hv : ∀ e, 0 ≤ v e) {E : C → Finset ι} {q : ℝ}
    (h : ∀ c, ∑ e ∈ E c, v e ≤ q) (A : Finset C) : colMu v E A ≤ q ^ A.card := by
  unfold colMu
  calc ∏ c ∈ A, ∑ e ∈ E c, v e ≤ ∏ _c ∈ A, q :=
        Finset.prod_le_prod (fun c _ => Finset.sum_nonneg fun e _ => hv e) (fun c _ => h c)
    _ = q ^ A.card := Finset.prod_const _

/-- The cone hypotheses give the hypotheses `GoodT` of the shared two-sector tree theorem on
physical sources. -/
theorem goodT_of_goodC {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hv : ∀ e, 0 ≤ v e) (hc : ConeCov w ev reg v)
    (oc : OCone S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint ((oc.ph ev).base a) ((oc.ph ev).base b)) :
    ∀ (t : TTree C) (p : TPos), GoodC oc ev reg v t p → GoodT (oc.ph ev) w t p := by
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
    refine ⟨ihl _ hl, ihr _ hr, fun A _ => ?_, fun s A _ => ?_, ?_, hacc⟩
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.measE p k)
        (fun c => (oc.measE p k c).biUnion reg)
        (fun c e he => Finset.subset_biUnion_of_mem reg he) hMdis A
      refine ⟨GG, cv, fun G hG => (sG G hG).trans ?_, wG.trans (colMu_le_pow hv hMw A)⟩
      intro y hy
      obtain ⟨c, hc', hy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨e, he, hy⟩ := Finset.mem_biUnion.mp hy
      rcases Finset.mem_union.mp (hMsub c e he hy) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc', h⟩)
    · obtain ⟨GG, cv, sG, wG⟩ := col_cover hw hc (oc.freshE p k s) (oc.Src p k) (hFsub s) hSS A
      exact ⟨GG, cv, sG, wG.trans (colMu_le_pow hv (hFw s) A)⟩
    · obtain ⟨GG, cv, sG, wG⟩ := any_cover hw hc (oc.rejE p k)
      exact ⟨GG, cv, fun G hG => (sG G hG).trans (Finset.biUnion_subset.mpr hRsub),
        wG.trans hRw⟩

/-- G2. The delivered outer ancilla, at the physical level: the root block of the shared
two-sector tree whose leaf and step contracts come from inner decoding events has, in both
sectors, the joint (old, last) contract with the tree numbers `numsT`, and the local contract
of its whole dirt with moments `wholeMu`. -/
theorem outer_tree_phys {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hv : ∀ e, 0 ≤ v e) (hc : ConeCov w ev reg v)
    (oc : OCone S ι C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint ((oc.ph ev).base a) ((oc.ph ev).base b))
    (t : TTree C) (p : TPos) (hadm : AdmT t) (hg : GoodC oc ev reg v t p) (s : Bool) :
    Contract2 w (oldT (oc.ph ev) t p) (lastT (oc.ph ev) t p) ((blkT (oc.ph ev) t p).1 s)
      ((blkT (oc.ph ev) t p).2.1 s) ((blkT (oc.ph ev) t p).2.2 s) ((numsT t).1 s)
      ((numsT t).2 s) ∧
    LContract w (oldT (oc.ph ev) t p) (lastT (oc.ph ev) t p) ((blkT (oc.ph ev) t p).1 s)
      (fun c => (blkT (oc.ph ev) t p).2.1 s c ∪ (blkT (oc.ph ev) t p).2.2 s c)
      ((numsT t).1 s) (wholeMu ((numsT t).2 s)) := by
  have h := tree_contract_two_addr hw (oc.ph ev) hbase t p hadm
    (goodT_of_goodC hw hv hc oc hbase t p hg) s
  exact ⟨h, lc_of_c2 hw h⟩

end Columns

#print axioms Columns.goodT_of_goodC
#print axioms Columns.outer_tree_phys

end FTQC
