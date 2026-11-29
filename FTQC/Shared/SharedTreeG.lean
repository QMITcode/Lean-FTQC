/-
Stage 7, R1 + R2 for the ONE-SECTOR shared tree (parallel to `tree_contract_shared`).

The tree shape `STree`, the physical realization `SPhys` and the region/event definitions
(`oldS`, `lastS`, `blkS`, `DisjS`) of stage 4 are reused unchanged: they depend on the
parameters only through `K` and `w_min`, so they are read through `toSP` (which sets the
unused scalar rates to `0`). New are the parameters `SParamsG` (moment-function rates), the
numbers `numsSG`, admissibility `AdmSG` and the hypotheses `GoodSG`, in which the rejecting
step events of attempt `k` may be covered inside `St0 ∪ ⋃_c lastS(survivor copy k) c`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTree
import FTQC.Shared.SharedG

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

/-- Global parameters with moment-function rates. -/
structure SParamsG (C : Type*) where
  K : ℕ
  wmin : ℕ
  gm : Finset C → ℝ
  gf : Finset C → ℝ
  rhoStep : ℝ

/-- the stage-4 parameters with the same `K`, `w_min`, `ρ_step` (rates unused) -/
def SParamsG.toSP {C : Type*} (tp : SParamsG C) : SParams := ⟨tp.K, tp.wmin, 0, 0, tp.rhoStep⟩

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

section Defs

variable [Fintype C]

noncomputable def nodeNumsSG (tp : SParamsG C) (a b : ℝ × (Finset C → Finset C → ℝ)) :
    ℝ × (Finset C → Finset C → ℝ) :=
  (junkG a.1 b.1 a.2 b.2 tp.gm tp.wmin / (1 - rhoS a.1 b.1 a.2 b.2 tp.rhoStep) +
      rhoS a.1 b.1 a.2 b.2 tp.rhoStep ^ tp.K,
   fun A A' => jointG a.1 b.1 a.2 b.2 tp.gm tp.gf A A' / (1 - rhoS a.1 b.1 a.2 b.2 tp.rhoStep))

noncomputable def numsSG (tp : SParamsG C) : STree C → ℝ × (Finset C → Finset C → ℝ)
  | .leaf pi mu => (pi, mu)
  | .node l r => nodeNumsSG tp (numsSG tp l) (numsSG tp r)

def AdmSG (tp : SParamsG C) : STree C → Prop
  | .leaf pi mu => 0 ≤ pi ∧ ∀ A A', 0 ≤ mu A A'
  | .node l r => AdmSG tp l ∧ AdmSG tp r ∧
      rhoS (numsSG tp l).1 (numsSG tp r).1 (numsSG tp l).2 (numsSG tp r).2 tp.rhoStep < 1

theorem numsSG_nonneg (tp : SParamsG C) (hgm : ∀ A, 0 ≤ tp.gm A) (hgf : ∀ A, 0 ≤ tp.gf A)
    (hr : 0 ≤ tp.rhoStep) :
    ∀ t : STree C, AdmSG tp t → 0 ≤ (numsSG tp t).1 ∧ ∀ A A', 0 ≤ (numsSG tp t).2 A A' := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node l r ihl ihr =>
    rintro ⟨hl, hr', hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr'
    have hpos : 0 ≤ 1 - rhoS (numsSG tp l).1 (numsSG tp r).1 (numsSG tp l).2 (numsSG tp r).2
        tp.rhoStep := by linarith
    have h0 := rhoS_nonneg (rs := tp.rhoStep) pl pr ml mr hr
    simp only [numsSG, nodeNumsSG]
    exact ⟨add_nonneg (div_nonneg (junkG_nonneg _ pl pr ml mr hgm) hpos) (pow_nonneg h0 _),
      fun A A' => div_nonneg (jointG_nonneg pl pr ml mr hgm hgf A A') hpos⟩

end Defs

section Events

variable [Fintype S] [Fintype C]

/-- Hypotheses at every instance (as `GoodS`, with R1 and R2): the step dirt `M` on `A` is
covered inside `St0 ∪ ⋃_{c∈A}` (survivor copy's latest-step sources) with weight `≤ gm A`;
the fresh dirt with weight `≤ gf A`; the rejecting step events inside
`St0 ∪ ⋃_c` (survivor copy's latest-step sources). -/
def GoodSG (ph : SPhys S C) (tp : SParamsG C) (w : S → ℝ) : STree C → TPos → Prop
  | .leaf pi mu, p =>
      Contract2 w (ph.leafT p) (ph.leafL p) (ph.leafJ p) (ph.leafDo p) (ph.leafDl p) pi mu
  | .node l r, p => ∀ k < tp.K,
      GoodSG ph tp w l ((false, k) :: p) ∧ GoodSG ph tp w r ((true, k) :: p) ∧
      (∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
        Covered (momEv ∅ (ph.M p k) A) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ A.biUnion (lastS ph tp.toSP l ((false, k) :: p))) ∧
        weight w E ≤ tp.gm A) ∧
      StepContractG w (ph.Src p k) (ph.f p k) tp.gf ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ univ.biUnion (lastS ph tp.toSP l ((false, k) :: p))) ∧
        weight w E ≤ tp.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkS ph tp.toSP l ((false, k) :: p)).1 ∨
        F ∈ (blkS ph tp.toSP r ((true, k) :: p)).1 ∨
        (∃ c, F ∈ (blkS ph tp.toSP l ((false, k) :: p)).2.1 c ∪
          (blkS ph tp.toSP l ((false, k) :: p)).2.2 c) ∨
        (∃ c, F ∈ (blkS ph tp.toSP r ((true, k) :: p)).2.1 c ∪
          (blkS ph tp.toSP r ((true, k) :: p)).2.2 c) ∨
        F ∈ ph.Rstep p k)

end Events

section Main

variable [Fintype S] [Fintype C]

/-- R1 + R2, one-sector shared tree (parallel to `tree_contract_shared`). -/
theorem tree_contract_sharedG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (tp : SParamsG C)
    (hgm : ∀ A, 0 ≤ tp.gm A) (hgf : ∀ A, 0 ≤ tp.gf A) (hr : 0 ≤ tp.rhoStep) (ph : SPhys S C) :
    ∀ (t : STree C) (p : TPos), AdmSG tp t → GoodSG ph tp w t p → DisjS ph tp.toSP t p →
      Contract2 w (oldS ph tp.toSP t p) (lastS ph tp.toSP t p) (blkS ph tp.toSP t p).1
        (blkS ph tp.toSP t p).2.1 (blkS ph tp.toSP t p).2.2 (numsSG tp t).1 (numsSG tp t).2 := by
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _; exact hg
  | node l r ihl ihr =>
    intro p hadm hg hd
    obtain ⟨hal, har, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsSG_nonneg tp hgm hgf hr l hal
    obtain ⟨pr, mr⟩ := numsSG_nonneg tp hgm hgf hr r har
    exact check_contractG hw tp.wmin tp.K
      (fun k => oldS ph tp.toSP l ((false, k) :: p)) (fun k => oldS ph tp.toSP r ((true, k) :: p))
      (ph.St0 p)
      (fun k => lastS ph tp.toSP l ((false, k) :: p))
      (fun k => lastS ph tp.toSP r ((true, k) :: p))
      (ph.Src p)
      (fun k => (blkS ph tp.toSP l ((false, k) :: p)).1)
      (fun k => (blkS ph tp.toSP r ((true, k) :: p)).1)
      (fun k => (blkS ph tp.toSP l ((false, k) :: p)).2.1)
      (fun k => (blkS ph tp.toSP l ((false, k) :: p)).2.2)
      (fun k => (blkS ph tp.toSP r ((true, k) :: p)).2.1)
      (fun k => (blkS ph tp.toSP r ((true, k) :: p)).2.2)
      (ph.M p) (ph.f p) (ph.R p) (ph.Rstep p)
      (numsSG tp l).1 (numsSG tp r).1 tp.rhoStep tp.gm tp.gf (numsSG tp l).2 (numsSG tp r).2
      (fun k hk => ihl _ hal (hg k hk).1 (hd.1 k hk).1)
      (fun k hk => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1)
      (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1)
      (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2)
      (fun k hk => surv_of_disj ph tp.toSP l _ (hd.1 k hk).1) (fun k hk => (hd.1 k hk).2.2) hd.2
      pl pr ml mr hgm hgf hr hrho

/-- Probability form at the root. -/
theorem tree_root_prG {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (tp : SParamsG C) (hgm : ∀ A, 0 ≤ tp.gm A) (hgf : ∀ A, 0 ≤ tp.gf A)
    (hr : 0 ≤ tp.rhoStep) (ph : SPhys S C) (t : STree C) (p : TPos) (hadm : AdmSG tp t)
    (hg : GoodSG ph tp w t p) (hd : DisjS ph tp.toSP t p) :
    Pr P (blkS ph tp.toSP t p).1 ≤ (numsSG tp t).1 ∧
    (∀ A : Finset C, A.Nonempty →
      Pr P (momEv (blkS ph tp.toSP t p).1
        (fun c => (blkS ph tp.toSP t p).2.1 c ∪ (blkS ph tp.toSP t p).2.2 c) A)
        ≤ wholeMu (numsSG tp t).2 A) := by
  have h := tree_contract_sharedG hw tp hgm hgf hr ph t p hadm hg hd
  refine ⟨(h.pr hP hLS).1, fun A hA => ?_⟩
  obtain ⟨E, h1, -, h3⟩ := (h.whole hw).2 A hA
  exact (L1_cover_bound hP hLS h1).trans h3

end Main

end Shared

#print axioms Shared.numsSG_nonneg
#print axioms Shared.tree_contract_sharedG
#print axioms Shared.tree_root_prG

end FTQC
