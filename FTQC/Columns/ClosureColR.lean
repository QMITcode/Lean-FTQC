/-
Stage 10A: the two-level closure theorem (tree form) with outer trees satisfying the
relaxed cone hypotheses `GoodCR` (R3: partner measurement cones may use the partner's latest
step at the same column; R4: correction cones may use both blocks' latest steps and the
column-local step sources at the same column; R5: leaf last-dirt cones may use the leaf's
old region, with column-local leaf cones; rejecting cones anywhere in the attempt's old
region). Parallel to `ClosureColG.lean`; the generic closure theorem `closure_cover` /
`closure_pr` of stage 6 is reused unchanged, and `U` is the same.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Cover.Substitution
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.OuterConeR

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Shared Closure

namespace TwoLevelC

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2] [Fintype Ω]

variable (X : TwoLevelC S I Cc ι Q1 Q2 Ω) (w : S → ℝ)

/-- Hypotheses of the closure theorem with inner ancillas from per-node disjoint-source trees
and outer ancillas from physical-level shared two-sector trees with the sharing of the real
outer check circuit (`GoodCR`: R3, R4, R5, rejection in the attempt's old region). Every field
except `B_good` (and the type of `oc`) is the corresponding field of `TreeHypG`. -/
structure TreeHypR (tA : Q1 → NTree I) (phA : Q1 → Phys S I) (sA : Q1 → Bool)
    (tB : Q2 → TTreeG Cc) (oc : Q2 → OConeR S ι Cc) (sB : Q2 → Bool) : Prop where
  w_nonneg : ∀ s, 0 ≤ w s
  -- inner ancillas from trees
  A_base : ∀ q, ∀ a b : Addr, a ≠ b → Disjoint ((phA q).base a) ((phA q).base b)
  A_adm : ∀ q, AdmN (tA q)
  A_good : ∀ q, GoodN (phA q) w (tA q) []
  eR1 : ∀ q, X.R1 q = srcN (phA q) (tA q) []
  eJ1 : ∀ q, X.J1 q = (blkN (phA q) (tA q) []).1 (sA q)
  eD1 : ∀ q, X.D1 q = (blkN (phA q) (tA q) []).2 (sA q)
  epi1 : ∀ q, X.pi1 q = (numsN (tA q)).1 (sA q)
  emu1 : ∀ q, X.mu1 q = (numsN (tA q)).2 (sA q)
  -- inner decoding events
  E_nodup : ∀ e, (X.anc1 e).Nodup
  E_loc : ∀ e i i', i ≠ i' → Disjoint (X.Loc1 e i) (X.Loc1 e i')
  E_locanc : ∀ e, ∀ a ∈ X.anc1 e, ∀ i, Disjoint (X.Loc1 e i) (X.R1 a)
  E_ancdisj : ∀ e, ∀ a ∈ X.anc1 e, ∀ b ∈ X.anc1 e, a ≠ b → Disjoint (X.R1 a) (X.R1 b)
  E_D1 : ∀ e, ∀ F ∈ X.Fail e, (∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
    X.t1 < (dirtSet (X.Loc1 e) (X.anc1 e) X.D1 F).card
  -- outer ancillas from physical-level R3+R4+R5 trees (`GoodCR`)
  B_base : ∀ q, ∀ a b : SAddr Cc, a ≠ b →
    Disjoint (((oc q).toOCone.ph X.ev1).base a) (((oc q).toOCone.ph X.ev1).base b)
  B_adm : ∀ q, AdmTG (tB q)
  B_good : ∀ q, GoodCR (oc q) X.ev1 X.RegE (X.v w) (tB q) []
  eT2 : ∀ q, X.T2 q = oldT ((oc q).toOCone.ph X.ev1) (tB q).forget []
  eL2 : ∀ q, X.L2 q = lastT ((oc q).toOCone.ph X.ev1) (tB q).forget []
  eJ2 : ∀ q, X.J2 q = (blkT ((oc q).toOCone.ph X.ev1) (tB q).forget []).1 (sB q)
  eD2 : ∀ q, X.D2 q = fun c => (blkT ((oc q).toOCone.ph X.ev1) (tB q).forget []).2.1 (sB q) c ∪
    (blkT ((oc q).toOCone.ph X.ev1) (tB q).forget []).2.2 (sB q) c
  epi2 : ∀ q, X.pi2 q = (numsTG (tB q)).1 (sB q)
  emu2 : ∀ q, X.mu2 q = wholeMu ((numsTG (tB q)).2 (sB q))
  -- outer decoding events of the program
  O_nodup : ∀ o, (X.anc2 o).Nodup
  O_ancdisj : ∀ o, ∀ a ∈ X.anc2 o, ∀ b ∈ X.anc2 o, a ≠ b → LDisj X.T2 X.L2 a b
  O_cone : ∀ o c, ∀ e ∈ X.inner2 o c, X.RegE e ⊆ X.Col o c
  O_coldisj : ∀ o c c', c ≠ c' → Disjoint (X.Col o c) (X.Col o c')
  O_oldcol : ∀ o, ∀ b ∈ X.anc2 o, ∀ c, Disjoint (X.Col o c) (X.T2 b)
  O_lastcol : ∀ o, ∀ b ∈ X.anc2 o, ∀ c c', c ≠ c' → Disjoint (X.Col o c) (X.L2 b c')
  O_del : ∀ o, ∀ b ∈ X.anc2 o, b ∈ X.del2
  O_D1 : ∀ o, ∀ F ∈ X.Exc o, (∃ b ∈ X.anc2 o, F ∈ X.J2 b) ∨
    X.t2 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨
      ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨ ∃ b ∈ X.anc2 o, F ∈ X.D2 b c)).card

variable {X w}

theorem hyp_of_treeHypR {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OConeR S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHypR w tA phA sA tB oc sB) : X.Hyp w := by
  have hw := hT.w_nonneg
  have A1c : ∀ a, Contract w (X.R1 a) (X.J1 a) (X.D1 a) (X.pi1 a) (X.mu1 a) := fun a => by
    rw [hT.eR1 a, hT.eJ1 a, hT.eD1 a, hT.epi1 a, hT.emu1 a]
    exact inner_anc_of_tree hw (phA a) (tA a) (hT.A_base a) (hT.A_adm a) (hT.A_good a) (sA a)
  have hcc : ConeCov w X.ev1 X.RegE (X.v w) := fun e =>
    cone_bad hw (hT.E_nodup e) (hT.E_loc e) (hT.E_locanc e) (hT.E_ancdisj e)
      (fun a _ => A1c a) X.t1
  exact
    { w_nonneg := hw
      A1_contract := A1c
      E_nodup := hT.E_nodup
      E_loc := hT.E_loc
      E_locanc := hT.E_locanc
      E_ancdisj := hT.E_ancdisj
      E_D1 := hT.E_D1
      B_contract := fun b => by
        rw [hT.eT2 b, hT.eL2 b, hT.eJ2 b, hT.eD2 b, hT.epi2 b, hT.emu2 b]
        exact (outer_tree_physR hw hcc (oc b) (hT.B_base b) (tB b) [] (hT.B_adm b)
          (hT.B_good b) (sB b)).2
      O_nodup := hT.O_nodup
      O_ancdisj := hT.O_ancdisj
      O_cone := hT.O_cone
      O_coldisj := hT.O_coldisj
      O_oldcol := hT.O_oldcol
      O_lastcol := hT.O_lastcol
      O_del := hT.O_del
      O_D1 := hT.O_D1 }

/-- R3 + R4 + R5: the two-level closure theorem with trees (parallel to `closure_treesCG`),
same `U`. Cover form and probability form. -/
theorem closure_treesR {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OConeR S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHypR w tA phA sA tB oc sB) :
    (∃ GG : Finset (Finset S), Covered X.Final GG ∧ weight w GG ≤ X.U w) ∧
    ∀ {P : Finset S → ℝ}, (∀ F, 0 ≤ P F) → LS P w → Pr P X.Final ≤ X.U w :=
  ⟨closure_cover (hyp_of_treeHypR hT), fun hP hLS => closure_pr hP hLS (hyp_of_treeHypR hT)⟩

/-- The relaxation at the level of the closure theorem: every program satisfying stage 7's
`TreeHypG` satisfies `TreeHypR` (outer cone data extended by empty column-local step
sources). -/
theorem treeHypR_of_treeHypG {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OCone S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHypG w tA phA sA tB oc sB) :
    X.TreeHypR w tA phA sA tB (fun q => ⟨oc q, fun _ _ _ => ∅⟩) sB where
  w_nonneg := hT.w_nonneg
  A_base := hT.A_base
  A_adm := hT.A_adm
  A_good := hT.A_good
  eR1 := hT.eR1
  eJ1 := hT.eJ1
  eD1 := hT.eD1
  epi1 := hT.epi1
  emu1 := hT.emu1
  E_nodup := hT.E_nodup
  E_loc := hT.E_loc
  E_locanc := hT.E_locanc
  E_ancdisj := hT.E_ancdisj
  E_D1 := hT.E_D1
  B_base := hT.B_base
  B_adm := hT.B_adm
  B_good := fun q => goodCR_of_goodCG (oc q) (hT.B_base q) (tB q) [] (hT.B_good q)
  eT2 := hT.eT2
  eL2 := hT.eL2
  eJ2 := hT.eJ2
  eD2 := hT.eD2
  epi2 := hT.epi2
  emu2 := hT.emu2
  O_nodup := hT.O_nodup
  O_ancdisj := hT.O_ancdisj
  O_cone := hT.O_cone
  O_coldisj := hT.O_coldisj
  O_oldcol := hT.O_oldcol
  O_lastcol := hT.O_lastcol
  O_del := hT.O_del
  O_D1 := hT.O_D1

end TwoLevelC

section Two

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2] [Fintype Ω]

open TwoLevelC

/-- Two sectors with R3+R4+R5 trees: the same inner trees, outer trees and cone data for both
sectors. -/
theorem two_sector_treesR {w : S → ℝ} {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (X : Bool → TwoLevelC S I Cc ι Q1 Q2 Ω) {tA : Q1 → NTree I} {phA : Q1 → Phys S I}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OConeR S ι Cc}
    (hT : ∀ s, (X s).TreeHypR w tA phA (fun _ => s) tB oc (fun _ => s)) :
    Pr P ((X false).Final ∪ (X true).Final) ≤ (X false).U w + (X true).U w :=
  two_sector_pr hP hLS X (fun s => hyp_of_treeHypR (hT s))

end Two

end Columns

#print axioms Columns.TwoLevelC.hyp_of_treeHypR
#print axioms Columns.TwoLevelC.closure_treesR
#print axioms Columns.two_sector_treesR
#print axioms Columns.TwoLevelC.treeHypR_of_treeHypG

end FTQC
