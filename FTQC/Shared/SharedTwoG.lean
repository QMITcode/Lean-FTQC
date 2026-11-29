/-
Stage 7, R1 + R2 for the TWO-SECTOR shared tree with per-node parameters (parallel to
`tree_contract_two` and `tree_contract_two_addr`).

`TTreeG` is `TTree` with per-node parameters `ParamsG` whose rates are moment functions
(`gm`, `gf s`). The physical realization `TPhys`, the regions `oldT`, `lastT`, the events
`blkT`, the disjointness structure `DisjT` and its derivation from addresses
(`disj_of_baseT`) are reused unchanged through `TTreeG.forget`, which keeps `K`, `w_min`,
`ρ_step` and sets the (unused) scalar rates to `0`. New are `numsTG`, `AdmTG` and `GoodTG`;
in `GoodTG` the rejecting step events of attempt `k` may be covered inside
`St0 ∪ ⋃_c lastT(survivor copy k) c` (R1).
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
import FTQC.Shared.SharedG

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

/-- Per-node parameters with moment-function rates. -/
structure ParamsG (C : Type*) where
  K : ℕ
  wmin : ℕ
  gm : Finset C → ℝ
  gf : Bool → Finset C → ℝ
  rhoStep : ℝ

/-- stage-3 parameters with the same `K`, `w_min`, `ρ_step` (rates unused) -/
def ParamsG.toP {C : Type*} (np : ParamsG C) : Params := ⟨np.K, np.wmin, 0, fun _ => 0, np.rhoStep⟩

/-- Two-sector tree with per-node moment-function rates. -/
inductive TTreeG (C : Type*) where
  | leaf (pi : Bool → ℝ) (mu : Bool → Finset C → Finset C → ℝ) : TTreeG C
  | node (x : Bool) (np : ParamsG C) (l r : TTreeG C) : TTreeG C

/-- the underlying stage-5 tree shape (same `K`, `w_min` at every node) -/
def TTreeG.forget {C : Type*} : TTreeG C → TTree C
  | .leaf pi mu => .leaf pi mu
  | .node x np l r => .node x np.toP l.forget r.forget

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

section Defs

variable [Fintype C]

def rhoTG (np : ParamsG C) (x : Bool) (a b : NumT C) : ℝ :=
  rhoS (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.rhoStep

/-- other-sector joint moment with a moment-function fresh rate -/
def otherMuG (muA muB : Finset C → Finset C → ℝ) (g : Finset C → ℝ) (A A' : Finset C) : ℝ :=
  (∑ A2 ∈ A.powerset, wholeMu muA A2 * prime (wholeMu muB) (A \ A2)) * prime g A'

noncomputable def nodeNumsTG (np : ParamsG C) (x : Bool) (a b : NumT C) : NumT C :=
  (fun s => if s = x then
      junkG (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.gm np.wmin / (1 - rhoTG np x a b) +
        rhoTG np x a b ^ np.K
    else (a.1 s + b.1 s) / (1 - rhoTG np x a b) + rhoTG np x a b ^ np.K,
   fun s A A' => if s = x then
      jointG (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.gm (np.gf x) A A' / (1 - rhoTG np x a b)
    else otherMuG (a.2 s) (b.2 s) (np.gf s) A A' / (1 - rhoTG np x a b))

noncomputable def numsTG : TTreeG C → NumT C
  | .leaf pi mu => (pi, mu)
  | .node x np l r => nodeNumsTG np x (numsTG l) (numsTG r)

def AdmTG : TTreeG C → Prop
  | .leaf pi mu => (∀ s, 0 ≤ pi s) ∧ ∀ s A A', 0 ≤ mu s A A'
  | .node x np l r => AdmTG l ∧ AdmTG r ∧ (∀ A, 0 ≤ np.gm A) ∧ (∀ s A, 0 ≤ np.gf s A) ∧
      0 ≤ np.rhoStep ∧ rhoTG np x (numsTG l) (numsTG r) < 1

lemma otherMuG_nonneg {muA muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ}
    (hA : ∀ A A', 0 ≤ muA A A') (hB : ∀ A A', 0 ≤ muB A A') (hg : ∀ A, 0 ≤ g A)
    (A A' : Finset C) : 0 ≤ otherMuG muA muB g A A' :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (wholeMu_nonneg hA _)
    (prime_nonneg (wholeMu_nonneg hB) _)) (prime_nonneg hg _)

theorem numsTG_nonneg :
    ∀ t : TTreeG C, AdmTG t → (∀ s, 0 ≤ (numsTG t).1 s) ∧ ∀ s A A', 0 ≤ (numsTG t).2 s A A' := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node x np l r ihl ihr =>
    rintro ⟨hl, hr, hgm, hgf, hrs, hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr
    have hpos : 0 ≤ 1 - rhoTG np x (numsTG l) (numsTG r) := by linarith
    have h0 : 0 ≤ rhoTG np x (numsTG l) (numsTG r) := rhoS_nonneg (pl x) (pr x) (ml x) (mr x) hrs
    refine ⟨fun s => ?_, fun s A A' => ?_⟩
    · simp only [numsTG, nodeNumsTG]
      split_ifs
      · exact add_nonneg (div_nonneg (junkG_nonneg _ (pl x) (pr x) (ml x) (mr x) hgm) hpos)
          (pow_nonneg h0 _)
      · exact add_nonneg (div_nonneg (add_nonneg (pl s) (pr s)) hpos) (pow_nonneg h0 _)
    · simp only [numsTG, nodeNumsTG]
      split_ifs
      · exact div_nonneg (jointG_nonneg (pl x) (pr x) (ml x) (mr x) hgm (hgf x) A A') hpos
      · exact div_nonneg (otherMuG_nonneg (ml s) (mr s) (hgf s) A A') hpos

end Defs

section Events

variable [Fintype S] [Fintype C]

/-- Hypotheses at every instance (as `GoodT`, with R1 and R2). -/
def GoodTG (ph : TPhys S C) (w : S → ℝ) : TTreeG C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract2 w (ph.leafT p) (ph.leafL p) (ph.leafJ p s)
      (ph.leafDo p s) (ph.leafDl p s) (pi s) (mu s)
  | .node x np l r, p => ∀ k < np.K,
      GoodTG ph w l ((false, k) :: p) ∧ GoodTG ph w r ((true, k) :: p) ∧
      (∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
        Covered (momEv ∅ (ph.M p k) A) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ A.biUnion (lastT ph l.forget ((false, k) :: p))) ∧
        weight w E ≤ np.gm A) ∧
      (∀ s, StepContractG w (ph.Src p k) (ph.f p k s) (np.gf s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ univ.biUnion (lastT ph l.forget ((false, k) :: p))) ∧
        weight w E ≤ np.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkT ph l.forget ((false, k) :: p)).1 x ∨
        F ∈ (blkT ph r.forget ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkT ph l.forget ((false, k) :: p)).2.1 x c ∪
          (blkT ph l.forget ((false, k) :: p)).2.2 x c) ∨
        (∃ c, F ∈ (blkT ph r.forget ((true, k) :: p)).2.1 x c ∪
          (blkT ph r.forget ((true, k) :: p)).2.2 x c) ∨
        F ∈ ph.Rstep p k)

end Events

section Main

variable [Fintype S] [Fintype C]

/-- R1 + R2: the two-sector shared tree theorem (parallel to `tree_contract_two`). -/
theorem tree_contract_twoG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C) :
    ∀ (t : TTreeG C) (p : TPos), AdmTG t → GoodTG ph w t p → DisjT ph t.forget p →
      ∀ s, Contract2 w (oldT ph t.forget p) (lastT ph t.forget p) ((blkT ph t.forget p).1 s)
        ((blkT ph t.forget p).2.1 s) ((blkT ph t.forget p).2.2 s) ((numsTG t).1 s)
        ((numsTG t).2 s) := by
  classical
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _ s; exact hg s
  | node x np l r ihl ihr =>
    intro p hadm hg hd s
    obtain ⟨hal, har, hgm, hgf, hrs, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsTG_nonneg l hal
    obtain ⟨pr, mr⟩ := numsTG_nonneg r har
    have hd1 : ∀ k < np.K, DisjT ph l.forget ((false, k) :: p) ∧
        DisjT ph r.forget ((true, k) :: p) ∧
        StepDisj (oldT ph l.forget ((false, k) :: p)) (lastT ph l.forget ((false, k) :: p))
          (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
          (ph.St0 p k) (ph.Src p k) := hd.1
    have hd2 : ∀ i j, i < j → j < np.K →
        Disjoint (attR (oldT ph l.forget ((false, i) :: p)) (lastT ph l.forget ((false, i) :: p))
            (oldT ph r.forget ((true, i) :: p) ∪
              univ.biUnion (lastT ph r.forget ((true, i) :: p)))
            (ph.St0 p i) (ph.Src p i))
          (attR (oldT ph l.forget ((false, j) :: p)) (lastT ph l.forget ((false, j) :: p))
            (oldT ph r.forget ((true, j) :: p) ∪
              univ.biUnion (lastT ph r.forget ((true, j) :: p)))
            (ph.St0 p j) (ph.Src p j)) := hd.2
    have hA2 : ∀ s', ∀ k < np.K, Contract2 w (oldT ph l.forget ((false, k) :: p))
        (lastT ph l.forget ((false, k) :: p)) ((blkT ph l.forget ((false, k) :: p)).1 s')
        ((blkT ph l.forget ((false, k) :: p)).2.1 s')
        ((blkT ph l.forget ((false, k) :: p)).2.2 s')
        ((numsTG l).1 s') ((numsTG l).2 s') :=
      fun s' k hk => ihl _ hal (hg k hk).1 (hd1 k hk).1 s'
    have hB2 : ∀ s', ∀ k < np.K, Contract2 w (oldT ph r.forget ((true, k) :: p))
        (lastT ph r.forget ((true, k) :: p)) ((blkT ph r.forget ((true, k) :: p)).1 s')
        ((blkT ph r.forget ((true, k) :: p)).2.1 s')
        ((blkT ph r.forget ((true, k) :: p)).2.2 s')
        ((numsTG r).1 s') ((numsTG r).2 s') :=
      fun s' k hk => ihr _ har (hg k hk).2.1 (hd1 k hk).2.1 s'
    by_cases hs : s = x
    · subst hs
      have key := check_contractG hw np.wmin np.K
        (fun k => oldT ph l.forget ((false, k) :: p)) (fun k => oldT ph r.forget ((true, k) :: p))
        (ph.St0 p)
        (fun k => lastT ph l.forget ((false, k) :: p))
        (fun k => lastT ph r.forget ((true, k) :: p))
        (ph.Src p)
        (fun k => (blkT ph l.forget ((false, k) :: p)).1 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).1 s)
        (fun k => (blkT ph l.forget ((false, k) :: p)).2.1 s)
        (fun k => (blkT ph l.forget ((false, k) :: p)).2.2 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).2.1 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).2.2 s)
        (ph.M p) (fun k => ph.f p k s) (ph.R p) (ph.Rstep p)
        ((numsTG l).1 s) ((numsTG r).1 s) np.rhoStep np.gm (np.gf s) ((numsTG l).2 s)
        ((numsTG r).2 s)
        (hA2 s) (hB2 s)
        (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1 s)
        (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2)
        (fun k hk => surv_of_disjT ph l.forget _ (hd1 k hk).1) (fun k hk => (hd1 k hk).2.2) hd2
        (pl s) (pr s) (ml s) (mr s) hgm (hgf s) hrs hrho
      have e1 : (blkT ph (TTreeG.node s np l r).forget p).1 s = deliv (ph.R p) (fun k =>
          (evKT ph p k s (blkT ph l.forget ((false, k) :: p))
            (blkT ph r.forget ((true, k) :: p))).Jout np.wmin) np.K ∪
            prefixEv (ph.R p) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT, if_true]
      have e2 : (blkT ph (TTreeG.node s np l r).forget p).2.1 s = fun c => deliv (ph.R p)
          (fun k => (evKT ph p k s (blkT ph l.forget ((false, k) :: p))
            (blkT ph r.forget ((true, k) :: p))).inhD c) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT, if_true]
      have e2' : (blkT ph (TTreeG.node s np l r).forget p).2.2 s = fun c => deliv (ph.R p)
          (fun k => ph.f p k s c) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT]
      have e3 : (numsTG (TTreeG.node s np l r)).1 s =
          junkG ((numsTG l).1 s) ((numsTG r).1 s) ((numsTG l).2 s) ((numsTG r).2 s) np.gm
            np.wmin /
            (1 - rhoS ((numsTG l).1 s) ((numsTG r).1 s) ((numsTG l).2 s) ((numsTG r).2 s)
              np.rhoStep) +
          rhoS ((numsTG l).1 s) ((numsTG r).1 s) ((numsTG l).2 s) ((numsTG r).2 s) np.rhoStep ^
            np.K := by
        simp only [numsTG, nodeNumsTG, rhoTG, if_true]
      have e4 : (numsTG (TTreeG.node s np l r)).2 s = fun A A' =>
          jointG ((numsTG l).1 s) ((numsTG r).1 s) ((numsTG l).2 s) ((numsTG r).2 s) np.gm
            (np.gf s) A A' /
            (1 - rhoS ((numsTG l).1 s) ((numsTG r).1 s) ((numsTG l).2 s) ((numsTG r).2 s)
              np.rhoStep) := by
        simp only [numsTG, nodeNumsTG, rhoTG, if_true]
      have e5 : oldT ph (TTreeG.node s np l r).forget p = (Finset.range np.K).biUnion fun k =>
          oldR (oldT ph l.forget ((false, k) :: p)) (lastT ph l.forget ((false, k) :: p))
            (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
            (ph.St0 p k) := rfl
      have e6 : lastT ph (TTreeG.node s np l r).forget p = fun c =>
          (Finset.range np.K).biUnion fun k => ph.Src p k c := rfl
      rw [e1, e2, e2', e3, e4, e5, e6]
      exact key
    · -- the other sector, through `other_retryG`, with the checked sector's rejection covers
      have hrej : ∀ k < np.K, ∃ RR : Finset (Finset S), Covered (ph.R p k) RR ∧
          (∀ G ∈ RR, G ⊆ oldR (oldT ph l.forget ((false, k) :: p))
            (lastT ph l.forget ((false, k) :: p))
            (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
            (ph.St0 p k)) ∧
          weight w RR ≤ rhoTG np x (numsTG l) (numsTG r) := fun k hk =>
        rejG_sub (gm := np.gm) (gf := np.gf x) hw (hA2 x k hk) (hB2 x k hk) (hg k hk).2.2.1
          ((hg k hk).2.2.2.1 x) (hg k hk).2.2.2.2.1 (hg k hk).2.2.2.2.2
          (surv_of_disjT ph l.forget _ (hd1 k hk).1) (hd1 k hk).2.2
      choose! RR hRc hRs hRw using hrej
      have hEJA : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph l.forget ((false, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph l.forget ((false, k) :: p)) ∧ weight w E ≤ (numsTG l).1 s :=
        fun k hk => (hA2 s k hk).1
      choose! EJA hJA sJA wJA using hEJA
      have hEAL : ∀ k < np.K, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
          ∃ E : Finset (Finset S), Covered (jointEv ((blkT ph l.forget ((false, k) :: p)).1 s)
            ((blkT ph l.forget ((false, k) :: p)).2.1 s)
            ((blkT ph l.forget ((false, k) :: p)).2.2 s) A A') E ∧
          (∀ G ∈ E, G ⊆ oldT ph l.forget ((false, k) :: p) ∪
            A'.biUnion (lastT ph l.forget ((false, k) :: p))) ∧
          weight w E ≤ (numsTG l).2 s A A' :=
        fun k hk A A' h1 h2 => (hA2 s k hk).2 A A' h1 h2
      choose! EAL hAL sAL wAL using hEAL
      have hBw : ∀ k < np.K, Contract w (oldT ph r.forget ((true, k) :: p) ∪
          univ.biUnion (lastT ph r.forget ((true, k) :: p)))
          ((blkT ph r.forget ((true, k) :: p)).1 s)
          (fun c => (blkT ph r.forget ((true, k) :: p)).2.1 s c ∪
            (blkT ph r.forget ((true, k) :: p)).2.2 s c)
          ((numsTG r).1 s) (wholeMu ((numsTG r).2 s)) := fun k hk => (hB2 s k hk).whole hw
      have hEJB : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph r.forget ((true, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph r.forget ((true, k) :: p) ∪
            univ.biUnion (lastT ph r.forget ((true, k) :: p))) ∧
          weight w E ≤ (numsTG r).1 s := fun k hk => (hBw k hk).1
      choose! EJB hJB sJB wJB using hEJB
      have hEB : ∀ k < np.K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
          Covered (momEv ((blkT ph r.forget ((true, k) :: p)).1 s) (fun c =>
            (blkT ph r.forget ((true, k) :: p)).2.1 s c ∪
              (blkT ph r.forget ((true, k) :: p)).2.2 s c) A) E ∧
          (∀ G ∈ E, G ⊆ oldT ph r.forget ((true, k) :: p) ∪
            univ.biUnion (lastT ph r.forget ((true, k) :: p))) ∧
          weight w E ≤ wholeMu ((numsTG r).2 s) A := fun k hk A hA => (hBw k hk).2 A hA
      choose! EB hB sB wB using hEB
      have hEf : ∀ k < np.K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
          Covered (momEv ∅ (ph.f p k s) A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion (ph.Src p k)) ∧
          weight w E ≤ np.gf s A := fun k hk A hA => (hg k hk).2.2.2.1 s A hA
      choose! Ef hf sf wf using hEf
      have hrho0 : 0 ≤ rhoTG np x (numsTG l) (numsTG r) :=
        rhoS_nonneg (pl x) (pr x) (ml x) (mr x) hrs
      have o := other_retryG hw np.K
        (TA := fun k => oldT ph l.forget ((false, k) :: p))
        (SB := fun k => oldT ph r.forget ((true, k) :: p) ∪
          univ.biUnion (lastT ph r.forget ((true, k) :: p)))
        (St0 := ph.St0 p) (SL := fun k => lastT ph l.forget ((false, k) :: p)) (Src := ph.Src p)
        (JA := fun k => (blkT ph l.forget ((false, k) :: p)).1 s)
        (JB := fun k => (blkT ph r.forget ((true, k) :: p)).1 s) (R := ph.R p) (RR := RR)
        (DAo := fun k => (blkT ph l.forget ((false, k) :: p)).2.1 s)
        (DAl := fun k => (blkT ph l.forget ((false, k) :: p)).2.2 s)
        (DB := fun k c => (blkT ph r.forget ((true, k) :: p)).2.1 s c ∪
          (blkT ph r.forget ((true, k) :: p)).2.2 s c)
        (f := fun k => ph.f p k s)
        (piA := (numsTG l).1 s) (piB := (numsTG r).1 s) (gf := np.gf s)
        (rho := rhoTG np x (numsTG l) (numsTG r))
        (muAL := (numsTG l).2 s) (muB := wholeMu ((numsTG r).2 s))
        hJA sJA wJA hJB sJB wJB hAL sAL wAL hB sB wB hf sf wf
        (fun k hk => (hd1 k hk).2.2) hRc hRs hRw hd2 (pl s) (pr s) (ml s)
        (fun A => wholeMu_nonneg (mr s) A) (hgf s) hrho0 hrho
      have e1 : (blkT ph (TTreeG.node x np l r).forget p).1 s = deliv (ph.R p) (fun k =>
          (blkT ph l.forget ((false, k) :: p)).1 s ∪ (blkT ph r.forget ((true, k) :: p)).1 s)
            np.K ∪ prefixEv (ph.R p) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT, hs, if_false]
      have e2 : (blkT ph (TTreeG.node x np l r).forget p).2.1 s = fun c => deliv (ph.R p)
          (fun k => ((blkT ph l.forget ((false, k) :: p)).2.1 s c ∪
            (blkT ph l.forget ((false, k) :: p)).2.2 s c) ∪
          ((blkT ph r.forget ((true, k) :: p)).2.1 s c ∪
            (blkT ph r.forget ((true, k) :: p)).2.2 s c)) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT, hs, if_false]
      have e2' : (blkT ph (TTreeG.node x np l r).forget p).2.2 s = fun c => deliv (ph.R p)
          (fun k => ph.f p k s c) np.K := by
        simp only [TTreeG.forget, ParamsG.toP, blkT, nodeEvT]
      have e3 : (numsTG (TTreeG.node x np l r)).1 s =
          ((numsTG l).1 s + (numsTG r).1 s) / (1 - rhoTG np x (numsTG l) (numsTG r)) +
            rhoTG np x (numsTG l) (numsTG r) ^ np.K := by
        simp only [numsTG, nodeNumsTG, hs, if_false]
      have e4 : (numsTG (TTreeG.node x np l r)).2 s = fun A A' =>
          otherMuG ((numsTG l).2 s) ((numsTG r).2 s) (np.gf s) A A' /
            (1 - rhoTG np x (numsTG l) (numsTG r)) := by
        simp only [numsTG, nodeNumsTG, hs, if_false]
      have e5 : oldT ph (TTreeG.node x np l r).forget p = (Finset.range np.K).biUnion fun k =>
          oldR (oldT ph l.forget ((false, k) :: p)) (lastT ph l.forget ((false, k) :: p))
            (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
            (ph.St0 p k) := rfl
      have e6 : lastT ph (TTreeG.node x np l r).forget p = fun c =>
          (Finset.range np.K).biUnion fun k => ph.Src p k c := rfl
      rw [e1, e2, e2', e3, e4, e5, e6]
      exact o

/-- Probability form at the root, both sectors. -/
theorem tree_two_prG {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C) (t : TTreeG C) (p : TPos) (hadm : AdmTG t)
    (hg : GoodTG ph w t p) (hd : DisjT ph t.forget p) (s : Bool) :
    Pr P ((blkT ph t.forget p).1 s) ≤ (numsTG t).1 s ∧
    (∀ A : Finset C, A.Nonempty →
      Pr P (momEv ((blkT ph t.forget p).1 s)
        (fun c => (blkT ph t.forget p).2.1 s c ∪ (blkT ph t.forget p).2.2 s c) A)
        ≤ wholeMu ((numsTG t).2 s) A) := by
  have h := tree_contract_twoG hw ph t p hadm hg hd s
  refine ⟨(h.pr hP hLS).1, fun A hA => ?_⟩
  obtain ⟨E, h1, -, h3⟩ := (h.whole hw).2 A hA
  exact (L1_cover_bound hP hLS h1).trans h3

/-- R1 + R2 with the region hypotheses derived from addresses (parallel to
`tree_contract_two_addr`). -/
theorem tree_contract_two_addrG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : TTreeG C) (p : TPos) (hadm : AdmTG t) (hg : GoodTG ph w t p) :
    ∀ s, Contract2 w (oldT ph t.forget p) (lastT ph t.forget p) ((blkT ph t.forget p).1 s)
      ((blkT ph t.forget p).2.1 s) ((blkT ph t.forget p).2.2 s) ((numsTG t).1 s)
      ((numsTG t).2 s) :=
  tree_contract_twoG hw ph t p hadm hg (disj_of_baseT ph hbase t.forget p)

end Main

end Shared

#print axioms Shared.numsTG_nonneg
#print axioms Shared.tree_contract_twoG
#print axioms Shared.tree_two_prG
#print axioms Shared.tree_contract_two_addrG

end FTQC
