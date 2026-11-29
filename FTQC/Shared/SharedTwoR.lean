/-
Stage 10A: the TWO-SECTOR shared tree with the sharing of the real outer check circuit
(R3, R4, rejection), parallel to `tree_contract_twoG` / `tree_contract_two_addrG`.

The tree `TTreeG`, its numbers `numsTG`, admissibility `AdmTG`, the physical realization
`TPhys`, the regions `oldT`, `lastT`, the events `blkT`, `DisjT` and the address lemma
`disj_of_baseT` are reused unchanged. New: the column-local step sources
`sc p k c` (a parameter of the hypotheses, `sc p k c ⊆ St0 p k`) and the hypotheses `GoodTR`:
* (R3) the partner-side step dirt `M p k` on `A` is covered inside
  `mRegR (St0 p k) (sc p k) (lastT survivor) (lastT partner) A`;
* (R4) the fresh dirt of EVERY sector is covered inside
  `⋃_{c∈A} (Src p k c ∪ lastT survivor c ∪ lastT partner c ∪ sc p k c)`;
* the rejecting step events are covered inside the attempt's old region `oldR`.
The conclusion is that of `tree_contract_twoG`, with the same numbers `numsTG`.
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
import FTQC.Shared.SharedTwoG
import FTQC.Shared.SharedR

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

section Events

variable [Fintype S] [Fintype C]

/-- the old region of attempt `k` of the node at `p` with children `l`, `r` -/
def attOld (ph : TPhys S C) (l r : TTree C) (p : TPos) (k : ℕ) : Finset S :=
  oldR (oldT ph l ((false, k) :: p)) (lastT ph l ((false, k) :: p))
    (oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p))) (ph.St0 p k)

/-- Hypotheses at every instance (as `GoodTG`, with R3, R4 and the general rejection
support). `sc p k c` are the column-local step sources of attempt `k` at `p`. -/
def GoodTR (ph : TPhys S C) (sc : TPos → ℕ → C → Finset S) (w : S → ℝ) :
    TTreeG C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract2 w (ph.leafT p) (ph.leafL p) (ph.leafJ p s)
      (ph.leafDo p s) (ph.leafDl p s) (pi s) (mu s)
  | .node x np l r, p => ∀ k < np.K,
      GoodTR ph sc w l ((false, k) :: p) ∧ GoodTR ph sc w r ((true, k) :: p) ∧
      (∀ c, sc p k c ⊆ ph.St0 p k) ∧
      (∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
        Covered (momEv ∅ (ph.M p k) A) E ∧
        (∀ G ∈ E, G ⊆ mRegR (ph.St0 p k) (sc p k) (lastT ph l.forget ((false, k) :: p))
          (lastT ph r.forget ((true, k) :: p)) A) ∧
        weight w E ≤ np.gm A) ∧
      (∀ s, StepContractG w (freshR (ph.Src p k) (lastT ph l.forget ((false, k) :: p))
        (lastT ph r.forget ((true, k) :: p)) (sc p k)) (ph.f p k s) (np.gf s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧
        (∀ G ∈ E, G ⊆ attOld ph l.forget r.forget p k) ∧ weight w E ≤ np.rhoStep) ∧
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

/-- R3 + R4 + rejection: the two-sector shared tree theorem (parallel to
`tree_contract_twoG`), same numbers `numsTG`. -/
theorem tree_contract_twoR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C)
    (sc : TPos → ℕ → C → Finset S) :
    ∀ (t : TTreeG C) (p : TPos), AdmTG t → GoodTR ph sc w t p → DisjT ph t.forget p →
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
    have hsA : ∀ k < np.K, Surv (oldT ph l.forget ((false, k) :: p))
        (lastT ph l.forget ((false, k) :: p)) := fun k hk =>
      surv_of_disjT ph l.forget _ (hd1 k hk).1
    have hsB : ∀ k < np.K, Surv (oldT ph r.forget ((true, k) :: p))
        (lastT ph r.forget ((true, k) :: p)) := fun k hk =>
      surv_of_disjT ph r.forget _ (hd1 k hk).2.1
    have e5 : oldT ph (TTreeG.node x np l r).forget p = (Finset.range np.K).biUnion fun k =>
        oldR (oldT ph l.forget ((false, k) :: p)) (lastT ph l.forget ((false, k) :: p))
          (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
          (ph.St0 p k) := rfl
    have e6 : lastT ph (TTreeG.node x np l r).forget p = fun c =>
        (Finset.range np.K).biUnion fun k => ph.Src p k c := rfl
    by_cases hs : s = x
    · subst hs
      have key := check_contractR hw np.wmin np.K
        (fun k => oldT ph l.forget ((false, k) :: p)) (fun k => oldT ph r.forget ((true, k) :: p))
        (ph.St0 p)
        (fun k => lastT ph l.forget ((false, k) :: p))
        (fun k => lastT ph r.forget ((true, k) :: p))
        (ph.Src p) (sc p)
        (fun k => (blkT ph l.forget ((false, k) :: p)).1 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).1 s)
        (fun k => (blkT ph l.forget ((false, k) :: p)).2.1 s)
        (fun k => (blkT ph l.forget ((false, k) :: p)).2.2 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).2.1 s)
        (fun k => (blkT ph r.forget ((true, k) :: p)).2.2 s)
        (ph.M p) (fun k => ph.f p k s) (ph.R p) (ph.Rstep p)
        ((numsTG l).1 s) ((numsTG r).1 s) np.rhoStep np.gm (np.gf s) ((numsTG l).2 s)
        ((numsTG r).2 s)
        (hA2 s) (hB2 s) (fun k hk => (hg k hk).2.2.1)
        (fun k hk => (hg k hk).2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.1 s)
        (fun k hk => (hg k hk).2.2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.2)
        hsA hsB (fun k hk => (hd1 k hk).2.2) hd2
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
      rw [e1, e2, e2', e3, e4, e5, e6]
      exact key
    · -- the other sector, through `other_retryR`, with the checked sector's rejection covers
      have hrej : ∀ k < np.K, ∃ RR : Finset (Finset S), Covered (ph.R p k) RR ∧
          (∀ G ∈ RR, G ⊆ oldR (oldT ph l.forget ((false, k) :: p))
            (lastT ph l.forget ((false, k) :: p))
            (oldT ph r.forget ((true, k) :: p) ∪ univ.biUnion (lastT ph r.forget ((true, k) :: p)))
            (ph.St0 p k)) ∧
          weight w RR ≤ rhoTG np x (numsTG l) (numsTG r) := fun k hk =>
        rejR_sub (gm := np.gm) (St0c := sc p k) hw (hA2 x k hk) (hB2 x k hk)
          (hg k hk).2.2.2.1 (hg k hk).2.2.2.2.2.1 (hg k hk).2.2.2.2.2.2 (hsA k hk) (hsB k hk)
          (hd1 k hk).2.2
      choose! RR hRc hRs hRw using hrej
      have hEJA : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph l.forget ((false, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph l.forget ((false, k) :: p)) ∧ weight w E ≤ (numsTG l).1 s :=
        fun k hk => (hA2 s k hk).1
      choose! EJA hJA sJA wJA using hEJA
      have hEJB : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph r.forget ((true, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph r.forget ((true, k) :: p)) ∧ weight w E ≤ (numsTG r).1 s :=
        fun k hk => (hB2 s k hk).1
      choose! EJB hJB sJB wJB using hEJB
      have hEAL : ∀ k < np.K, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
          ∃ E : Finset (Finset S), Covered (jointEv ((blkT ph l.forget ((false, k) :: p)).1 s)
            ((blkT ph l.forget ((false, k) :: p)).2.1 s)
            ((blkT ph l.forget ((false, k) :: p)).2.2 s) A A') E ∧
          (∀ G ∈ E, G ⊆ oldT ph l.forget ((false, k) :: p) ∪
            A'.biUnion (lastT ph l.forget ((false, k) :: p))) ∧
          weight w E ≤ (numsTG l).2 s A A' :=
        fun k hk A A' h1 h2 => (hA2 s k hk).2 A A' h1 h2
      choose! EAL hAL sAL wAL using hEAL
      have hEBL : ∀ k < np.K, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
          ∃ E : Finset (Finset S), Covered (jointEv ((blkT ph r.forget ((true, k) :: p)).1 s)
            ((blkT ph r.forget ((true, k) :: p)).2.1 s)
            ((blkT ph r.forget ((true, k) :: p)).2.2 s) A A') E ∧
          (∀ G ∈ E, G ⊆ oldT ph r.forget ((true, k) :: p) ∪
            A'.biUnion (lastT ph r.forget ((true, k) :: p))) ∧
          weight w E ≤ (numsTG r).2 s A A' :=
        fun k hk A A' h1 h2 => (hB2 s k hk).2 A A' h1 h2
      choose! EBL hBL sBL wBL using hEBL
      have hEf : ∀ k < np.K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
          Covered (momEv ∅ (ph.f p k s) A) E ∧
          (∀ G ∈ E, G ⊆ A.biUnion (freshR (ph.Src p k) (lastT ph l.forget ((false, k) :: p))
            (lastT ph r.forget ((true, k) :: p)) (sc p k))) ∧
          weight w E ≤ np.gf s A := fun k hk A hA => (hg k hk).2.2.2.2.1 s A hA
      choose! Ef hf sf wf using hEf
      have hrho0 : 0 ≤ rhoTG np x (numsTG l) (numsTG r) :=
        rhoS_nonneg (pl x) (pr x) (ml x) (mr x) hrs
      have o := other_retryR hw np.K
        (TA := fun k => oldT ph l.forget ((false, k) :: p))
        (TB := fun k => oldT ph r.forget ((true, k) :: p))
        (St0 := ph.St0 p) (SL := fun k => lastT ph l.forget ((false, k) :: p))
        (SLB := fun k => lastT ph r.forget ((true, k) :: p)) (Src := ph.Src p) (St0c := sc p)
        (JA := fun k => (blkT ph l.forget ((false, k) :: p)).1 s)
        (JB := fun k => (blkT ph r.forget ((true, k) :: p)).1 s) (R := ph.R p) (RR := RR)
        (DAo := fun k => (blkT ph l.forget ((false, k) :: p)).2.1 s)
        (DAl := fun k => (blkT ph l.forget ((false, k) :: p)).2.2 s)
        (DBo := fun k => (blkT ph r.forget ((true, k) :: p)).2.1 s)
        (DBl := fun k => (blkT ph r.forget ((true, k) :: p)).2.2 s)
        (f := fun k => ph.f p k s)
        (piA := (numsTG l).1 s) (piB := (numsTG r).1 s) (gf := np.gf s)
        (rho := rhoTG np x (numsTG l) (numsTG r))
        (muAL := (numsTG l).2 s) (muBL := (numsTG r).2 s)
        hJA sJA wJA hJB sJB wJB hAL sAL wAL hBL sBL wBL hf sf wf hsA hsB
        (fun k hk => (hd1 k hk).2.2) (fun k hk => (hg k hk).2.2.1) hRc hRs hRw hd2
        (pl s) (pr s) (ml s) (mr s) (hgf s) hrho0 hrho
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
      rw [e1, e2, e2', e3, e4, e5, e6]
      exact o

/-- Probability form at the root, both sectors. -/
theorem tree_two_prR {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C) (sc : TPos → ℕ → C → Finset S) (t : TTreeG C)
    (p : TPos) (hadm : AdmTG t) (hg : GoodTR ph sc w t p) (hd : DisjT ph t.forget p)
    (s : Bool) :
    Pr P ((blkT ph t.forget p).1 s) ≤ (numsTG t).1 s ∧
    (∀ A : Finset C, A.Nonempty →
      Pr P (momEv ((blkT ph t.forget p).1 s)
        (fun c => (blkT ph t.forget p).2.1 s c ∪ (blkT ph t.forget p).2.2 s c) A)
        ≤ wholeMu ((numsTG t).2 s) A) := by
  have h := tree_contract_twoR hw ph sc t p hadm hg hd s
  refine ⟨(h.pr hP hLS).1, fun A hA => ?_⟩
  obtain ⟨E, h1, -, h3⟩ := (h.whole hw).2 A hA
  exact (L1_cover_bound hP hLS h1).trans h3

/-- R3 + R4 + rejection with the region hypotheses derived from addresses (parallel to
`tree_contract_two_addrG`). -/
theorem tree_contract_two_addrR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C)
    (sc : TPos → ℕ → C → Finset S)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : TTreeG C) (p : TPos) (hadm : AdmTG t) (hg : GoodTR ph sc w t p) :
    ∀ s, Contract2 w (oldT ph t.forget p) (lastT ph t.forget p) ((blkT ph t.forget p).1 s)
      ((blkT ph t.forget p).2.1 s) ((blkT ph t.forget p).2.2 s) ((numsTG t).1 s)
      ((numsTG t).2 s) :=
  tree_contract_twoR hw ph sc t p hadm hg (disj_of_baseT ph hbase t.forget p)

end Main

end Shared

#print axioms Shared.tree_contract_twoR
#print axioms Shared.tree_two_prR
#print axioms Shared.tree_contract_two_addrR

end FTQC
