/-
Stage 6, G3 and G4: the two-level closure theorem with H9 (disjoint cones of distinct inner
decoding events) REPLACED by a hypothesis on columns, and with the outer ancillas at the
physical level (G2). No level-1 pattern, no level-1 local-stochastic statement and no
substitution lemma is used: everything is a cover by sets of physical sources.

G3: `TwoLevelC`, `TwoLevelC.Hyp`, `closure_cover`, `closure_pr`; with trees:
`TwoLevelC.TreeHyp`, `closure_treesC`.
G4: `two_sector_cover`, `two_sector_pr`, `two_sector_trees`.

Built on stages 1-5, `Columns.lean` and `OuterCone.lean`, all unchanged.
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

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Shared Closure

/-- The data of a two-level program, one Pauli sector, all events on PHYSICAL patterns. -/
structure TwoLevelC (S I Cc ι Q1 Q2 Ω : Type*) where
  /-- inner ancillas -/
  R1 : Q1 → Finset S
  J1 : Q1 → Finset (Finset S)
  D1 : Q1 → I → Finset (Finset S)
  pi1 : Q1 → ℝ
  mu1 : Q1 → Finset I → ℝ
  /-- inner decoding events -/
  Loc1 : ι → I → Finset S
  anc1 : ι → List Q1
  Fail : ι → Finset (Finset S)
  t1 : ℕ
  /-- outer ancillas: old region, latest-step sources per column, junk, dirt, numbers -/
  T2 : Q2 → Finset S
  L2 : Q2 → Cc → Finset S
  J2 : Q2 → Finset (Finset S)
  D2 : Q2 → Cc → Finset (Finset S)
  pi2 : Q2 → ℝ
  mu2 : Q2 → Finset Cc → ℝ
  /-- outer decoding events: inner events of column `c`, column sets, consumed outer
  ancillas, the event "exceeds its radius", the outer radius -/
  inner2 : Ω → Cc → Finset ι
  Col : Ω → Cc → Finset S
  anc2 : Ω → List Q2
  Exc : Ω → Finset (Finset S)
  t2 : ℕ
  del2 : Finset Q2

namespace TwoLevelC

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2] [Fintype Ω]

variable (X : TwoLevelC S I Cc ι Q1 Q2 Ω) (w : S → ℝ)

/-- bad event of the inner decoding event `e` (consumed inner ancilla junk, or more than `t1`
dirty coordinates) -/
def ev1 (e : ι) : Finset (Finset S) := coneBad X.J1 X.D1 (X.Loc1 e) (X.anc1 e) X.t1

/-- its weight -/
def v (e : ι) : ℝ := coneW w (X.Loc1 e) (X.anc1 e) X.pi1 X.mu1 X.t1

/-- its cone -/
def RegE (e : ι) : Finset S := univ.biUnion (X.Loc1 e) ∪ (X.anc1 e).toFinset.biUnion X.R1

/-- the final bound -/
def U : ℝ := ∑ b ∈ X.del2, X.pi2 b + ∑ o, progW (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2

/-- the final event: a delivered outer ancilla is junk, or an outer event exceeds its radius -/
def Final : Finset (Finset S) :=
  univ.filter (fun F => (∃ b ∈ X.del2, F ∈ X.J2 b) ∨ ∃ o, F ∈ X.Exc o)

/-- The hypotheses (see REPORT6 for the numbering). -/
structure Hyp : Prop where
  w_nonneg : ∀ s, 0 ≤ w s
  A1_contract : ∀ a, Contract w (X.R1 a) (X.J1 a) (X.D1 a) (X.pi1 a) (X.mu1 a)
  E_nodup : ∀ e, (X.anc1 e).Nodup
  E_loc : ∀ e i i', i ≠ i' → Disjoint (X.Loc1 e i) (X.Loc1 e i')
  E_locanc : ∀ e, ∀ a ∈ X.anc1 e, ∀ i, Disjoint (X.Loc1 e i) (X.R1 a)
  E_ancdisj : ∀ e, ∀ a ∈ X.anc1 e, ∀ b ∈ X.anc1 e, a ≠ b → Disjoint (X.R1 a) (X.R1 b)
  E_D1 : ∀ e, ∀ F ∈ X.Fail e, (∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
    X.t1 < (dirtSet (X.Loc1 e) (X.anc1 e) X.D1 F).card
  B_contract : ∀ b, LContract w (X.T2 b) (X.L2 b) (X.J2 b) (X.D2 b) (X.pi2 b) (X.mu2 b)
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

/-- Every inner decoding event has a cover of its bad event inside its cone with weight
`≤ v e` (cor:tail inside the cone; no disjointness between events). -/
theorem cone_cov (hX : X.Hyp w) : ConeCov w X.ev1 X.RegE (X.v w) := fun e =>
  cone_bad hX.w_nonneg (hX.E_nodup e) (hX.E_loc e) (hX.E_locanc e) (hX.E_ancdisj e)
    (fun a _ => hX.A1_contract a) X.t1

/-- THE TWO-LEVEL CLOSURE THEOREM WITH COLUMNS, cover form. -/
theorem closure_cover (hX : X.Hyp w) :
    ∃ GG : Finset (Finset S), Covered X.Final GG ∧ weight w GG ≤ X.U w := by
  classical
  have hw := hX.w_nonneg
  have hcc := cone_cov hX
  choose EJ cEJ _sEJ wEJ using fun b => (hX.B_contract b).1
  have hT := fun o => prog_tail hw hcc (X.Col o) (hX.O_cone o) (hX.O_coldisj o)
    (hX.O_nodup o) (fun b _ => hX.B_contract b) (hX.O_oldcol o) (hX.O_lastcol o)
    (hX.O_ancdisj o) X.t2
  choose TF cTF _sTF wTF using hT
  have junk : ∀ F, ∀ b ∈ X.del2, F ∈ X.J2 b →
      ∃ G ∈ X.del2.biUnion EJ ∪ univ.biUnion TF, G ⊆ F := fun F b hb hFb => by
    obtain ⟨G, hG, hGF⟩ := cEJ b F hFb
    exact ⟨G, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb, hG⟩), hGF⟩
  refine ⟨X.del2.biUnion EJ ∪ univ.biUnion TF, fun F hF => ?_, ?_⟩
  · rcases (Finset.mem_filter.mp hF).2 with ⟨b, hb, hFb⟩ | ⟨o, ho⟩
    · exact junk F b hb hFb
    · by_cases hj : ∃ b ∈ X.anc2 o, F ∈ X.J2 b
      · obtain ⟨b, hb, hFb⟩ := hj
        exact junk F b (hX.O_del o b hb) hFb
      · have hcard : X.t2 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨
            ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨ ∃ b ∈ X.anc2 o, F ∈ X.D2 b c)).card := by
          rcases hX.O_D1 o F ho with h | h
          · exact absurd h hj
          · exact h
        have hmem : F ∈ progEv X.ev1 (X.inner2 o) X.J2 X.D2 (X.anc2 o) X.t2 := by
          refine mem_progEv.mpr ⟨fun b hb h => hj ⟨b, hb, h⟩, lt_of_lt_of_le hcard
            (Finset.card_le_card fun c hc => ?_)⟩
          obtain ⟨-, h⟩ := Finset.mem_filter.mp hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases h with ⟨e, he, h⟩ | h
          · refine Or.inl ⟨e, he, mem_coneBad.mpr ?_⟩
            rcases h with h | h
            · exact hX.E_D1 e F h
            · exact Or.inl h
          · exact Or.inr h
        obtain ⟨G, hG, hGF⟩ := cTF o F hmem
        exact ⟨G, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, hG⟩),
          hGF⟩
  · unfold U
    refine (L2_weight_union hw _ _).trans (add_le_add ?_ ?_)
    · exact (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun b _ => wEJ b)
    · exact (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun o _ => wTF o)

/-- THE TWO-LEVEL CLOSURE THEOREM WITH COLUMNS, probability form: `Pr[Final] ≤ U` for every
local-stochastic law with weights `w` on the physical sources. -/
theorem closure_pr {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hX : X.Hyp w) :
    Pr P X.Final ≤ X.U w := by
  obtain ⟨GG, c, wt⟩ := closure_cover hX
  exact (L1_cover_bound hP hLS c).trans wt

/-! ### With the ancillas supplied by trees -/

variable (X w)

/-- Hypotheses of the closure theorem when the inner ancillas are root blocks of per-node
disjoint-source trees (stage 5, T2) and the outer ancillas are root blocks of shared
two-sector trees on PHYSICAL sources whose leaf and step contracts come from inner decoding
events (G2). -/
structure TreeHyp (tA : Q1 → NTree I) (phA : Q1 → Phys S I) (sA : Q1 → Bool)
    (tB : Q2 → TTree Cc) (oc : Q2 → OCone S ι Cc) (sB : Q2 → Bool) : Prop where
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
  -- outer ancillas from physical-level trees
  B_base : ∀ q, ∀ a b : SAddr Cc, a ≠ b →
    Disjoint (((oc q).ph X.ev1).base a) (((oc q).ph X.ev1).base b)
  B_adm : ∀ q, AdmT (tB q)
  B_good : ∀ q, GoodC (oc q) X.ev1 X.RegE (X.v w) (tB q) []
  eT2 : ∀ q, X.T2 q = oldT ((oc q).ph X.ev1) (tB q) []
  eL2 : ∀ q, X.L2 q = lastT ((oc q).ph X.ev1) (tB q) []
  eJ2 : ∀ q, X.J2 q = (blkT ((oc q).ph X.ev1) (tB q) []).1 (sB q)
  eD2 : ∀ q, X.D2 q = fun c => (blkT ((oc q).ph X.ev1) (tB q) []).2.1 (sB q) c ∪
    (blkT ((oc q).ph X.ev1) (tB q) []).2.2 (sB q) c
  epi2 : ∀ q, X.pi2 q = (numsT (tB q)).1 (sB q)
  emu2 : ∀ q, X.mu2 q = wholeMu ((numsT (tB q)).2 (sB q))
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

theorem hyp_of_treeHyp {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTree Cc} {oc : Q2 → OCone S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHyp w tA phA sA tB oc sB) : X.Hyp w := by
  have hw := hT.w_nonneg
  have A1_pi : ∀ a, 0 ≤ X.pi1 a := fun a => by
    rw [hT.epi1 a]; exact (numsN_nonneg (tA a) (hT.A_adm a)).1 _
  have A1_mu : ∀ a A, 0 ≤ X.mu1 a A := fun a A => by
    rw [hT.emu1 a]; exact (numsN_nonneg (tA a) (hT.A_adm a)).2 _ A
  have A1c : ∀ a, Contract w (X.R1 a) (X.J1 a) (X.D1 a) (X.pi1 a) (X.mu1 a) := fun a => by
    rw [hT.eR1 a, hT.eJ1 a, hT.eD1 a, hT.epi1 a, hT.emu1 a]
    exact inner_anc_of_tree hw (phA a) (tA a) (hT.A_base a) (hT.A_adm a) (hT.A_good a) (sA a)
  have hv : ∀ e, 0 ≤ X.v w e := fun e => coneW_nonneg hw _ _ A1_pi A1_mu _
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
        exact (outer_tree_phys hw hv hcc (oc b) (hT.B_base b) (tB b) [] (hT.B_adm b)
          (hT.B_good b) (sB b)).2
      O_nodup := hT.O_nodup
      O_ancdisj := hT.O_ancdisj
      O_cone := hT.O_cone
      O_coldisj := hT.O_coldisj
      O_oldcol := hT.O_oldcol
      O_lastcol := hT.O_lastcol
      O_del := hT.O_del
      O_D1 := hT.O_D1 }

/-- G3 with trees: inner ancillas from per-node disjoint-source trees, outer ancillas from
physical-level shared two-sector trees built from inner decoding events. Cover form and
probability form. -/
theorem closure_treesC {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTree Cc} {oc : Q2 → OCone S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHyp w tA phA sA tB oc sB) :
    (∃ GG : Finset (Finset S), Covered X.Final GG ∧ weight w GG ≤ X.U w) ∧
    ∀ {P : Finset S → ℝ}, (∀ F, 0 ≤ P F) → LS P w → Pr P X.Final ≤ X.U w :=
  ⟨closure_cover (hyp_of_treeHyp hT), fun hP hLS => closure_pr hP hLS (hyp_of_treeHyp hT)⟩

end TwoLevelC

/-! ### G4: two sectors -/

section Two

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2] [Fintype Ω]

open TwoLevelC

/-- G4, cover form: for the two Pauli sectors `X false`, `X true` (same physical sources and
weights), "the final event of some sector" is covered with weight `≤ U(false) + U(true)` (L2). -/
theorem two_sector_cover {w : S → ℝ} (X : Bool → TwoLevelC S I Cc ι Q1 Q2 Ω)
    (hX : ∀ s, (X s).Hyp w) :
    ∃ GG : Finset (Finset S), Covered ((X false).Final ∪ (X true).Final) GG ∧
      weight w GG ≤ (X false).U w + (X true).U w := by
  obtain ⟨G0, c0, w0⟩ := closure_cover (hX false)
  obtain ⟨G1, c1, w1⟩ := closure_cover (hX true)
  exact ⟨G0 ∪ G1, L2_cover_union c0 c1,
    (L2_weight_union (hX false).w_nonneg G0 G1).trans (add_le_add w0 w1)⟩

/-- G4, probability form. -/
theorem two_sector_pr {w : S → ℝ} {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (X : Bool → TwoLevelC S I Cc ι Q1 Q2 Ω) (hX : ∀ s, (X s).Hyp w) :
    Pr P ((X false).Final ∪ (X true).Final) ≤ (X false).U w + (X true).U w := by
  obtain ⟨GG, c, wt⟩ := two_sector_cover X hX
  exact (L1_cover_bound hP hLS c).trans wt

/-- G4 with trees: the same inner trees, outer trees and cone data for both sectors; sector
`s` reads sector `s` of every inner and outer ancilla. -/
theorem two_sector_trees {w : S → ℝ} {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (X : Bool → TwoLevelC S I Cc ι Q1 Q2 Ω) {tA : Q1 → NTree I} {phA : Q1 → Phys S I}
    {tB : Q2 → TTree Cc} {oc : Q2 → OCone S ι Cc}
    (hT : ∀ s, (X s).TreeHyp w tA phA (fun _ => s) tB oc (fun _ => s)) :
    Pr P ((X false).Final ∪ (X true).Final) ≤ (X false).U w + (X true).U w :=
  two_sector_pr hP hLS X (fun s => hyp_of_treeHyp (hT s))

end Two

end Columns

#print axioms Columns.TwoLevelC.cone_cov
#print axioms Columns.TwoLevelC.closure_cover
#print axioms Columns.TwoLevelC.closure_pr
#print axioms Columns.TwoLevelC.hyp_of_treeHyp
#print axioms Columns.TwoLevelC.closure_treesC
#print axioms Columns.two_sector_cover
#print axioms Columns.two_sector_pr
#print axioms Columns.two_sector_trees

end FTQC
