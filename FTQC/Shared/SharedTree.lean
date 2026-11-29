/-
Stage 4, part 3: tree induction with shared sources.

A tree of checks (all checking the same sector). At every node and every attempt `k`, the
step dirt `M` of the partner's side may use, at coordinate set `A`, the LATEST-STEP sources
of the survivor copy of that attempt at the coordinates of `A` (`lastS`). The latest-step
sources of a delivered block are the fresh-dirt sources of its root node, united over that
node's attempts: `lastS (node l r) p c = ⋃_k Src p k c`.
Every block carries a joint (old, last) contract (`Contract2`). Failure of all attempts of a
node is junk (`+ ρ^K`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

/-- A tree of checks: leaves carry a joint contract `(π, μ(A, A'))`; `node l r` checks with
survivor `l` and partner `r`. -/
inductive STree (C : Type*) where
  | leaf (pi : ℝ) (mu : Finset C → Finset C → ℝ) : STree C
  | node (l r : STree C) : STree C

/-- Global parameters (the same at every node). -/
structure SParams where
  K : ℕ
  wmin : ℕ
  qm : ℝ
  qg : ℝ
  rhoStep : ℝ

/-- Physical realization, indexed by positions (stage-3 `TPos`) and attempts. -/
structure SPhys (S C : Type*) where
  leafJ : TPos → Finset (Finset S)
  leafDo : TPos → C → Finset (Finset S)
  leafDl : TPos → C → Finset (Finset S)
  leafT : TPos → Finset S
  leafL : TPos → C → Finset S
  St0 : TPos → ℕ → Finset S
  Src : TPos → ℕ → C → Finset S
  M : TPos → ℕ → C → Finset (Finset S)
  f : TPos → ℕ → C → Finset (Finset S)
  R : TPos → ℕ → Finset (Finset S)
  Rstep : TPos → ℕ → Finset (Finset S)

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Sources and numbers -/

section Defs

variable [Fintype C]

/-- latest-step sources of the block delivered at `p` -/
def lastS (ph : SPhys S C) (tp : SParams) : STree C → TPos → C → Finset S
  | .leaf _ _, p => ph.leafL p
  | .node _ _, p => fun c => (Finset.range tp.K).biUnion fun k => ph.Src p k c

/-- old region of the block delivered at `p` -/
def oldS (ph : SPhys S C) (tp : SParams) : STree C → TPos → Finset S
  | .leaf _ _, p => ph.leafT p
  | .node l r, p => (Finset.range tp.K).biUnion fun k =>
      oldR (oldS ph tp l ((false, k) :: p)) (lastS ph tp l ((false, k) :: p))
        (oldS ph tp r ((true, k) :: p) ∪ univ.biUnion (lastS ph tp r ((true, k) :: p)))
        (ph.St0 p k)

/-- the one-check formulas -/
noncomputable def nodeNumsS (tp : SParams) (a b : ℝ × (Finset C → Finset C → ℝ)) :
    ℝ × (Finset C → Finset C → ℝ) :=
  (junkS a.1 b.1 a.2 b.2 tp.qm tp.wmin / (1 - rhoS a.1 b.1 a.2 b.2 tp.rhoStep) +
      rhoS a.1 b.1 a.2 b.2 tp.rhoStep ^ tp.K,
   fun A A' => jointS a.1 b.1 a.2 b.2 tp.qm tp.qg A A' / (1 - rhoS a.1 b.1 a.2 b.2 tp.rhoStep))

noncomputable def numsS (tp : SParams) : STree C → ℝ × (Finset C → Finset C → ℝ)
  | .leaf pi mu => (pi, mu)
  | .node l r => nodeNumsS tp (numsS tp l) (numsS tp r)

def AdmS (tp : SParams) : STree C → Prop
  | .leaf pi mu => 0 ≤ pi ∧ ∀ A A', 0 ≤ mu A A'
  | .node l r => AdmS tp l ∧ AdmS tp r ∧
      rhoS (numsS tp l).1 (numsS tp r).1 (numsS tp l).2 (numsS tp r).2 tp.rhoStep < 1

theorem numsS_nonneg (tp : SParams) (hqm : 0 ≤ tp.qm) (hqg : 0 ≤ tp.qg)
    (hr : 0 ≤ tp.rhoStep) :
    ∀ t : STree C, AdmS tp t → 0 ≤ (numsS tp t).1 ∧ ∀ A A', 0 ≤ (numsS tp t).2 A A' := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node l r ihl ihr =>
    rintro ⟨hl, hr', hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr'
    have hpos : 0 ≤ 1 - rhoS (numsS tp l).1 (numsS tp r).1 (numsS tp l).2 (numsS tp r).2
        tp.rhoStep := by linarith
    have h0 := rhoS_nonneg (rs := tp.rhoStep) pl pr ml mr hr
    simp only [numsS, nodeNumsS]
    exact ⟨add_nonneg (div_nonneg (junkS_nonneg _ pl pr ml mr hqm) hpos) (pow_nonneg h0 _),
      fun A A' => div_nonneg (jointS_nonneg pl pr ml mr hqm hqg A A') hpos⟩

/-- The disjointness structure: leaves have the survivor structure; at every node and
attempt the survivor copy (old region, latest-step sources), the partner copy (whole), the
step region `St0` and the fresh-dirt sources `Src c` are as in `StepDisj`; different
attempts are disjoint. -/
def DisjS (ph : SPhys S C) (tp : SParams) : STree C → TPos → Prop
  | .leaf _ _, p => Surv (ph.leafT p) (ph.leafL p)
  | .node l r, p =>
      (∀ k < tp.K, DisjS ph tp l ((false, k) :: p) ∧ DisjS ph tp r ((true, k) :: p) ∧
        StepDisj (oldS ph tp l ((false, k) :: p)) (lastS ph tp l ((false, k) :: p))
          (oldS ph tp r ((true, k) :: p) ∪ univ.biUnion (lastS ph tp r ((true, k) :: p)))
          (ph.St0 p k) (ph.Src p k)) ∧
      ∀ i j, i < j → j < tp.K →
        Disjoint (attR (oldS ph tp l ((false, i) :: p)) (lastS ph tp l ((false, i) :: p))
            (oldS ph tp r ((true, i) :: p) ∪ univ.biUnion (lastS ph tp r ((true, i) :: p)))
            (ph.St0 p i) (ph.Src p i))
          (attR (oldS ph tp l ((false, j) :: p)) (lastS ph tp l ((false, j) :: p))
            (oldS ph tp r ((true, j) :: p) ∪ univ.biUnion (lastS ph tp r ((true, j) :: p)))
            (ph.St0 p j) (ph.Src p j))

/-- Every delivered block has the survivor structure (old region disjoint from the
latest-step sources, which are pairwise disjoint). -/
theorem surv_of_disj [Fintype S] (ph : SPhys S C) (tp : SParams) :
    ∀ (t : STree C) (p : TPos), DisjS ph tp t p → Surv (oldS ph tp t p) (lastS ph tp t p) := by
  intro t
  induction t with
  | leaf pi mu => intro p h; exact h
  | node l r _ _ =>
    intro p h
    exact out_surv (fun k hk => (h.1 k hk).2.2) h.2

end Defs

/-! ### Events and hypotheses -/

section Events

variable [Fintype S] [Fintype C]

/-- (junk flag, old dirt, last dirt) of a block -/
abbrev Blk (S C : Type*) := Finset (Finset S) × (C → Finset (Finset S)) × (C → Finset (Finset S))

/-- the stage-2 event data of attempt `k` at `p`, with `D = old ∪ last` for both inputs -/
def evK (ph : SPhys S C) (p : TPos) (k : ℕ) (a b : Blk S C) : CheckData S C :=
  evData a.1 b.1 (fun c => a.2.1 c ∪ a.2.2 c) (fun c => b.2.1 c ∪ b.2.2 c) (ph.M p k) (ph.f p k)

/-- the delivered block of a node: junk = delivered `J'` or all attempts rejected;
old dirt = delivered inherited dirt; last dirt = delivered fresh dirt -/
def nodeEvS (ph : SPhys S C) (tp : SParams) (p : TPos) (a b : ℕ → Blk S C) : Blk S C :=
  (deliv (ph.R p) (fun k => (evK ph p k (a k) (b k)).Jout tp.wmin) tp.K ∪ prefixEv (ph.R p) tp.K,
   fun c => deliv (ph.R p) (fun k => (evK ph p k (a k) (b k)).inhD c) tp.K,
   fun c => deliv (ph.R p) (fun k => ph.f p k c) tp.K)

def blkS (ph : SPhys S C) (tp : SParams) : STree C → TPos → Blk S C
  | .leaf _ _, p => (ph.leafJ p, ph.leafDo p, ph.leafDl p)
  | .node l r, p => nodeEvS ph tp p (fun k => blkS ph tp l ((false, k) :: p))
      (fun k => blkS ph tp r ((true, k) :: p))

/-- Hypotheses at every instance: leaf joint contracts; the step dirt `M` covered inside
`St0 ∪ ⋃_{c ∈ A}` (survivor copy's latest-step sources at `c`) — THE SHARING; the fresh dirt
covered inside `⋃_{c ∈ A} Src c`; the rejecting step events covered inside `St0`; the
acceptance rule. -/
def GoodS (ph : SPhys S C) (tp : SParams) (w : S → ℝ) : STree C → TPos → Prop
  | .leaf pi mu, p =>
      Contract2 w (ph.leafT p) (ph.leafL p) (ph.leafJ p) (ph.leafDo p) (ph.leafDl p) pi mu
  | .node l r, p => ∀ k < tp.K,
      GoodS ph tp w l ((false, k) :: p) ∧ GoodS ph tp w r ((true, k) :: p) ∧
      (∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
        Covered (momEv ∅ (ph.M p k) A) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ A.biUnion (lastS ph tp l ((false, k) :: p))) ∧
        weight w E ≤ tp.qm ^ A.card) ∧
      StepContract w (ph.Src p k) (ph.f p k) tp.qg ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧ (∀ G ∈ E, G ⊆ ph.St0 p k) ∧
        weight w E ≤ tp.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkS ph tp l ((false, k) :: p)).1 ∨
        F ∈ (blkS ph tp r ((true, k) :: p)).1 ∨
        (∃ c, F ∈ (blkS ph tp l ((false, k) :: p)).2.1 c ∪ (blkS ph tp l ((false, k) :: p)).2.2 c) ∨
        (∃ c, F ∈ (blkS ph tp r ((true, k) :: p)).2.1 c ∪ (blkS ph tp r ((true, k) :: p)).2.2 c) ∨
        F ∈ ph.Rstep p k)

end Events

/-! ### The tree theorem -/

section Main

variable [Fintype S] [Fintype C]

theorem tree_contract_shared {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (tp : SParams)
    (hqm : 0 ≤ tp.qm) (hqg : 0 ≤ tp.qg) (hr : 0 ≤ tp.rhoStep) (ph : SPhys S C) :
    ∀ (t : STree C) (p : TPos), AdmS tp t → GoodS ph tp w t p → DisjS ph tp t p →
      Contract2 w (oldS ph tp t p) (lastS ph tp t p) (blkS ph tp t p).1
        (blkS ph tp t p).2.1 (blkS ph tp t p).2.2 (numsS tp t).1 (numsS tp t).2 := by
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _; exact hg
  | node l r ihl ihr =>
    intro p hadm hg hd
    obtain ⟨hal, har, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsS_nonneg tp hqm hqg hr l hal
    obtain ⟨pr, mr⟩ := numsS_nonneg tp hqm hqg hr r har
    exact check_contract2 hw tp.wmin tp.K
      (fun k => oldS ph tp l ((false, k) :: p)) (fun k => oldS ph tp r ((true, k) :: p))
      (ph.St0 p)
      (fun k => lastS ph tp l ((false, k) :: p)) (fun k => lastS ph tp r ((true, k) :: p))
      (ph.Src p)
      (fun k => (blkS ph tp l ((false, k) :: p)).1) (fun k => (blkS ph tp r ((true, k) :: p)).1)
      (fun k => (blkS ph tp l ((false, k) :: p)).2.1)
      (fun k => (blkS ph tp l ((false, k) :: p)).2.2)
      (fun k => (blkS ph tp r ((true, k) :: p)).2.1)
      (fun k => (blkS ph tp r ((true, k) :: p)).2.2)
      (ph.M p) (ph.f p) (ph.R p) (ph.Rstep p)
      (numsS tp l).1 (numsS tp r).1 tp.qm tp.qg tp.rhoStep (numsS tp l).2 (numsS tp r).2
      (fun k hk => ihl _ hal (hg k hk).1 (hd.1 k hk).1)
      (fun k hk => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1)
      (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1)
      (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2)
      (fun k hk => surv_of_disj ph tp l _ (hd.1 k hk).1) (fun k hk => (hd.1 k hk).2.2) hd.2
      pl pr ml mr hqm hqg hr hrho

/-- Probability form at the root: junk, and every joint (old, last) moment event; and the
moments of the whole delivered dirt `D = old ∪ last`. -/
theorem tree_root_pr {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (tp : SParams) (hqm : 0 ≤ tp.qm) (hqg : 0 ≤ tp.qg)
    (hr : 0 ≤ tp.rhoStep) (ph : SPhys S C) (t : STree C) (p : TPos) (hadm : AdmS tp t)
    (hg : GoodS ph tp w t p) (hd : DisjS ph tp t p) :
    Pr P (blkS ph tp t p).1 ≤ (numsS tp t).1 ∧
    (∀ A : Finset C, A.Nonempty →
      Pr P (momEv (blkS ph tp t p).1 (fun c => (blkS ph tp t p).2.1 c ∪ (blkS ph tp t p).2.2 c) A)
        ≤ wholeMu (numsS tp t).2 A) := by
  have h := tree_contract_shared hw tp hqm hqg hr ph t p hadm hg hd
  refine ⟨(h.pr hP hLS).1, fun A hA => ?_⟩
  obtain ⟨E, h1, -, h3⟩ := (h.whole hw).2 A hA
  exact (L1_cover_bound hP hLS h1).trans h3

/-- Uniform complete binary tree of depth `h` with the same leaf contract everywhere. -/
def completeS (pi : ℝ) (mu : Finset C → Finset C → ℝ) : ℕ → STree C
  | 0 => .leaf pi mu
  | h + 1 => .node (completeS pi mu h) (completeS pi mu h)

lemma numsS_complete (tp : SParams) (pi : ℝ) (mu : Finset C → Finset C → ℝ) (h : ℕ) :
    numsS tp (completeS pi mu (h + 1)) =
      nodeNumsS tp (numsS tp (completeS pi mu h)) (numsS tp (completeS pi mu h)) := rfl

end Main

end Shared

#print axioms Shared.numsS_nonneg
#print axioms Shared.surv_of_disj
#print axioms Shared.tree_contract_shared
#print axioms Shared.tree_root_pr

end FTQC
