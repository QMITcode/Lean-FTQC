/-
Stage 3, part S2 (honest finite-K version): the tree theorem with FAILURE COUNTED AS JUNK.

In `TreeInduction.lean` the delivered events `deliv R _ K` are empty when all `K` attempts of
a node are rejected, so a block whose attempts all failed counts as CLEAN there. Here the
event "all `K` attempts rejected" (`prefixEv R K`) is added to the junk flag of both sectors
of every node, and the junk numbers get `+ ρ^K` (`check_contract_fail`). The dirt numbers are
unchanged. Same tree, positions, physical data, sources and disjointness as in
`TreeInduction.lean` (reused); only the events, the hypotheses that mention them, and the
numbers are re-defined (suffix `F`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction

namespace FTQC

open Finset

namespace Stage3

open CoverAlgebra FilterCalculus

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Numbers -/

section NumbersF

variable [Fintype C]

/-- The one-check formulas with failure counted as junk (`check_contract_fail`). -/
noncomputable def nodeNumsF (tp : Params) (x : Bool) (a b : (Bool → ℝ) × (Bool → Finset C → ℝ)) :
    (Bool → ℝ) × (Bool → Finset C → ℝ) :=
  (fun s => if s = x then
      junkN (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm tp.wmin / (1 - nodeRho tp x a b)
        + nodeRho tp x a b ^ tp.K
    else (a.1 s + b.1 s) / (1 - nodeRho tp x a b) + nodeRho tp x a b ^ tp.K,
   fun s A => if s = x then
      dirtN (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm (tp.qg x) A / (1 - nodeRho tp x a b)
    else dirtON (a.2 s) (b.2 s) (tp.qg s) A / (1 - nodeRho tp x a b))

/-- The contract numbers `(π, μ)` per sector of the block delivered by a tree. -/
noncomputable def numsF (tp : Params) : PTree C → (Bool → ℝ) × (Bool → Finset C → ℝ)
  | .leaf pi mu => (pi, mu)
  | .node x l r => nodeNumsF tp x (numsF tp l) (numsF tp r)

/-- Admissibility: leaf numbers nonnegative, `ρ < 1` at every node. -/
def AdmF (tp : Params) : PTree C → Prop
  | .leaf pi mu => (∀ s, 0 ≤ pi s) ∧ ∀ s A, 0 ≤ mu s A
  | .node x l r => AdmF tp l ∧ AdmF tp r ∧ nodeRho tp x (numsF tp l) (numsF tp r) < 1

theorem numsF_nonneg (tp : Params) (hqm : 0 ≤ tp.qm) (hqg : ∀ s, 0 ≤ tp.qg s)
    (hrs : 0 ≤ tp.rhoStep) :
    ∀ t : PTree C, AdmF tp t → (∀ s, 0 ≤ (numsF tp t).1 s) ∧ ∀ s A, 0 ≤ (numsF tp t).2 s A := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node x l r ihl ihr =>
    rintro ⟨hl, hr, hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr
    have hpos : 0 ≤ 1 - nodeRho tp x (numsF tp l) (numsF tp r) := by linarith
    have hrho0 : 0 ≤ nodeRho tp x (numsF tp l) (numsF tp r) ^ tp.K :=
      pow_nonneg (rhoN_nonneg (pl x) (pr x) (ml x) (mr x) hrs) _
    refine ⟨fun s => ?_, fun s A => ?_⟩
    · simp only [numsF, nodeNumsF]
      split_ifs
      · exact add_nonneg (div_nonneg (junkN_nonneg _ (pl x) (pr x) (ml x) (mr x) hqm) hpos) hrho0
      · exact add_nonneg (div_nonneg (add_nonneg (pl s) (pr s)) hpos) hrho0
    · simp only [numsF, nodeNumsF]
      split_ifs
      · exact div_nonneg (dirtN_nonneg (pl x) (pr x) (ml x) (mr x) hqm (hqg x) A) hpos
      · exact div_nonneg (dirtON_nonneg (ml s) (mr s) (hqg s) A) hpos

end NumbersF


section EventsF

variable [Fintype S] [Fintype C]

/-- Events of the block delivered by a node checking `x` at position `p`, given the events
`a k`, `b k` of the subtree copies of attempt `k`: the filter rule in the checked sector, the
other-sector rule otherwise, at the first non-rejected attempt. -/
def nodeEvF (ph : Phys S C) (tp : Params) (x : Bool) (p : TPos)
    (a b : ℕ → (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S))) :
    (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S)) :=
  (fun s => deliv (ph.R p) (fun k => if s = x then
      (evData ((a k).1 x) ((b k).1 x) ((a k).2 x) ((b k).2 x) (ph.Mc p k)
        (ph.f p k x)).Jout tp.wmin
      else (a k).1 s ∪ (b k).1 s) tp.K ∪ prefixEv (ph.R p) tp.K,
   fun s c => deliv (ph.R p) (fun k => if s = x then
      (evData ((a k).1 x) ((b k).1 x) ((a k).2 x) ((b k).2 x) (ph.Mc p k)
        (ph.f p k x)).Dout c
      else (evData ((a k).1 s) ((b k).1 s) ((a k).2 s) ((b k).2 s) (ph.Mc p k)
        (ph.f p k s)).DoutO c) tp.K)

/-- (junk flag, dirty sets) per sector of the block delivered by `t` at position `p`. -/
def blkF (ph : Phys S C) (tp : Params) :
    PTree C → TPos → (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S))
  | .leaf _ _, p => (ph.leafJ p, ph.leafD p)
  | .node x l r, p => nodeEvF ph tp x p (fun k => blkF ph tp l ((false, k) :: p))
      (fun k => blkF ph tp r ((true, k) :: p))

/-- Probabilistic and deterministic hypotheses at every instance (no disjointness): leaf
contracts; step locality and step contracts; the rejecting-step cover; the acceptance rule
(rejection only if a checked-sector flag is on, a checked-sector coordinate is dirty in
either input, or the rejecting step event occurs). -/
def GoodF (ph : Phys S C) (tp : Params) (w : S → ℝ) : PTree C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract w (ph.leafSrc p) (ph.leafJ p s) (ph.leafD p s) (pi s) (mu s)
  | .node x l r, p => ∀ k < tp.K,
      GoodF ph tp w l ((false, k) :: p) ∧ GoodF ph tp w r ((true, k) :: p) ∧
      (∀ c, ph.Src p k c ⊆ ph.St p k) ∧
      (∀ c c', c ≠ c' → Disjoint (ph.Src p k c) (ph.Src p k c')) ∧
      StepContract w (ph.Src p k) (ph.Mc p k) tp.qm ∧
      (∀ s, StepContract w (ph.Src p k) (ph.f p k s) (tp.qg s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧ (∀ G ∈ E, G ⊆ ph.St p k) ∧
        weight w E ≤ tp.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkF ph tp l ((false, k) :: p)).1 x ∨
        F ∈ (blkF ph tp r ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkF ph tp l ((false, k) :: p)).2 x c) ∨
        (∃ c, F ∈ (blkF ph tp r ((true, k) :: p)).2 x c) ∨ F ∈ ph.Rstep p k)

end EventsF

section MainF

variable [Fintype S] [Fintype C]

lemma blkF_node (ph : Phys S C) (tp : Params) (x : Bool) (l r : PTree C) (p : TPos) :
    blkF ph tp (.node x l r) p = nodeEvF ph tp x p (fun k => blkF ph tp l ((false, k) :: p))
      (fun k => blkF ph tp r ((true, k) :: p)) := rfl

theorem tree_contract_fail {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (tp : Params) (hqm : 0 ≤ tp.qm)
    (hqg : ∀ s, 0 ≤ tp.qg s) (hr : 0 ≤ tp.rhoStep) (ph : Phys S C) :
    ∀ (t : PTree C) (p : TPos), AdmF tp t → GoodF ph tp w t p → Disj ph tp t p →
      ∀ s, Contract w (src ph tp t p) ((blkF ph tp t p).1 s) ((blkF ph tp t p).2 s)
        ((numsF tp t).1 s) ((numsF tp t).2 s) := by
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _ s; exact hg s
  | node x l r ihl ihr =>
    intro p hadm hg hd s
    obtain ⟨hal, har, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsF_nonneg tp hqm hqg hr l hal
    obtain ⟨pr, mr⟩ := numsF_nonneg tp hqm hqg hr r har
    have key := check_contract_fail hw x tp.wmin tp.K
      (fun k => src ph tp l ((false, k) :: p)) (fun k => src ph tp r ((true, k) :: p))
      (ph.St p) (ph.Src p)
      (fun k => (blkF ph tp l ((false, k) :: p)).1) (fun k => (blkF ph tp r ((true, k) :: p)).1)
      (fun k => (blkF ph tp l ((false, k) :: p)).2) (fun k => (blkF ph tp r ((true, k) :: p)).2)
      (ph.Mc p) (ph.f p) (ph.R p) (ph.Rstep p)
      (numsF tp l).1 (numsF tp r).1 (numsF tp l).2 (numsF tp r).2 tp.qm tp.qg tp.rhoStep
      (fun k hk s => ihl _ hal (hg k hk).1 (hd.1 k hk).1 s)
      (fun k hk s => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1 s)
      (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.1) (fun k hk => (hd.1 k hk).2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.2.2)
      (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1) hd.2
      (fun k hk => (hg k hk).2.2.2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.2.2)
      pl pr ml mr hqm hqg hr hrho
    rw [blkF_node]
    by_cases hs : s = x
    · subst hs
      have e1 : (nodeEvF ph tp s p (fun k => blkF ph tp l ((false, k) :: p))
          (fun k => blkF ph tp r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (evData ((blkF ph tp l ((false, k) :: p)).1 s)
            ((blkF ph tp r ((true, k) :: p)).1 s) ((blkF ph tp l ((false, k) :: p)).2 s)
            ((blkF ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Jout tp.wmin)
            tp.K ∪ prefixEv (ph.R p) tp.K := by
        simp only [nodeEvF, if_true]
      have e2 : (nodeEvF ph tp s p (fun k => blkF ph tp l ((false, k) :: p))
          (fun k => blkF ph tp r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blkF ph tp l ((false, k) :: p)).1 s)
            ((blkF ph tp r ((true, k) :: p)).1 s) ((blkF ph tp l ((false, k) :: p)).2 s)
            ((blkF ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Dout c)
            tp.K := by
        simp only [nodeEvF, if_true]
      have e3 : (numsF tp (.node s l r)).1 s =
          junkN ((numsF tp l).1 s) ((numsF tp r).1 s) ((numsF tp l).2 s) ((numsF tp r).2 s)
            tp.qm tp.wmin / (1 - rhoN ((numsF tp l).1 s) ((numsF tp r).1 s) ((numsF tp l).2 s)
            ((numsF tp r).2 s) tp.rhoStep) + rhoN ((numsF tp l).1 s) ((numsF tp r).1 s)
            ((numsF tp l).2 s) ((numsF tp r).2 s) tp.rhoStep ^ tp.K := by
        simp only [numsF, nodeNumsF, nodeRho, if_true]
      have e4 : (numsF tp (.node s l r)).2 s =
          fun A => dirtN ((numsF tp l).1 s) ((numsF tp r).1 s) ((numsF tp l).2 s)
            ((numsF tp r).2 s) tp.qm (tp.qg s) A / (1 - rhoN ((numsF tp l).1 s)
            ((numsF tp r).1 s) ((numsF tp l).2 s) ((numsF tp r).2 s) tp.rhoStep) := by
        simp only [numsF, nodeNumsF, nodeRho, if_true]
      rw [e1, e2, e3, e4]
      exact key.1
    · have e1 : (nodeEvF ph tp x p (fun k => blkF ph tp l ((false, k) :: p))
          (fun k => blkF ph tp r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (blkF ph tp l ((false, k) :: p)).1 s ∪
            (blkF ph tp r ((true, k) :: p)).1 s) tp.K ∪ prefixEv (ph.R p) tp.K := by
        simp only [nodeEvF, hs, if_false]
      have e2 : (nodeEvF ph tp x p (fun k => blkF ph tp l ((false, k) :: p))
          (fun k => blkF ph tp r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blkF ph tp l ((false, k) :: p)).1 s)
            ((blkF ph tp r ((true, k) :: p)).1 s) ((blkF ph tp l ((false, k) :: p)).2 s)
            ((blkF ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).DoutO c)
            tp.K := by
        simp only [nodeEvF, hs, if_false]
      have e3 : (numsF tp (.node x l r)).1 s =
          ((numsF tp l).1 s + (numsF tp r).1 s) / (1 - rhoN ((numsF tp l).1 x) ((numsF tp r).1 x)
            ((numsF tp l).2 x) ((numsF tp r).2 x) tp.rhoStep) + rhoN ((numsF tp l).1 x)
            ((numsF tp r).1 x) ((numsF tp l).2 x) ((numsF tp r).2 x) tp.rhoStep ^ tp.K := by
        simp only [numsF, nodeNumsF, nodeRho, hs, if_false]
      have e4 : (numsF tp (.node x l r)).2 s =
          fun A => dirtON ((numsF tp l).2 s) ((numsF tp r).2 s) (tp.qg s) A /
            (1 - rhoN ((numsF tp l).1 x) ((numsF tp r).1 x) ((numsF tp l).2 x)
            ((numsF tp r).2 x) tp.rhoStep) := by
        simp only [numsF, nodeNumsF, nodeRho, hs, if_false]
      rw [e1, e2, e3, e4]
      exact key.2 s hs

end MainF

/-- Failure-as-junk tree theorem with the disjointness structure from the address
condition. -/
theorem tree_contract_fail_addr [Fintype S] [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (tp : Params) (hqm : 0 ≤ tp.qm) (hqg : ∀ s, 0 ≤ tp.qg s) (hr : 0 ≤ tp.rhoStep)
    (ph : Phys S C) (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : PTree C) (p : TPos) (hadm : AdmF tp t) (hg : GoodF ph tp w t p) :
    ∀ s, Contract w (src ph tp t p) ((blkF ph tp t p).1 s) ((blkF ph tp t p).2 s)
      ((numsF tp t).1 s) ((numsF tp t).2 s) :=
  tree_contract_fail hw tp hqm hqg hr ph t p hadm hg (disj_of_base ph tp hbase t p)

end Stage3

#print axioms Stage3.numsF_nonneg
#print axioms Stage3.tree_contract_fail
#print axioms Stage3.tree_contract_fail_addr

end FTQC
