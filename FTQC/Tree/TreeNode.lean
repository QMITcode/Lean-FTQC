/-
Stage 5, T2: the disjoint-source purification tree of stage 3 (failure counted as junk) with
PER-NODE PARAMETERS: every node carries its own `Params` (`K`, `w_min`, `q_m`, `q_g s`,
`ρ_step`). Same physical data (`Phys`), same one-check formulas (`nodeNumsF`), same events
(`nodeEvF`) as `TreeFail.lean`; only the parameters move from a global argument into the
nodes. Includes the address form (`disj_of_baseN`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Stage3

open CoverAlgebra FilterCalculus

/-- A purification tree with per-node parameters. -/
inductive NTree (C : Type*) where
  | leaf (pi : Bool → ℝ) (mu : Bool → Finset C → ℝ) : NTree C
  | node (x : Bool) (tp : Params) (l r : NTree C) : NTree C

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

section NumbersN

variable [Fintype C]

noncomputable def numsN : NTree C → (Bool → ℝ) × (Bool → Finset C → ℝ)
  | .leaf pi mu => (pi, mu)
  | .node x tp l r => nodeNumsF tp x (numsN l) (numsN r)

/-- admissibility: leaf numbers and node parameters nonnegative, `ρ < 1` at every node -/
def AdmN : NTree C → Prop
  | .leaf pi mu => (∀ s, 0 ≤ pi s) ∧ ∀ s A, 0 ≤ mu s A
  | .node x tp l r => AdmN l ∧ AdmN r ∧ 0 ≤ tp.qm ∧ (∀ s, 0 ≤ tp.qg s) ∧ 0 ≤ tp.rhoStep ∧
      nodeRho tp x (numsN l) (numsN r) < 1

theorem numsN_nonneg :
    ∀ t : NTree C, AdmN t → (∀ s, 0 ≤ (numsN t).1 s) ∧ ∀ s A, 0 ≤ (numsN t).2 s A := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node x tp l r ihl ihr =>
    rintro ⟨hl, hr, hqm, hqg, hrs, hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr
    have hpos : 0 ≤ 1 - nodeRho tp x (numsN l) (numsN r) := by linarith
    have hrho0 : 0 ≤ nodeRho tp x (numsN l) (numsN r) ^ tp.K :=
      pow_nonneg (rhoN_nonneg (pl x) (pr x) (ml x) (mr x) hrs) _
    refine ⟨fun s => ?_, fun s A => ?_⟩
    · simp only [numsN, nodeNumsF]
      split_ifs
      · exact add_nonneg (div_nonneg (junkN_nonneg _ (pl x) (pr x) (ml x) (mr x) hqm) hpos) hrho0
      · exact add_nonneg (div_nonneg (add_nonneg (pl s) (pr s)) hpos) hrho0
    · simp only [numsN, nodeNumsF]
      split_ifs
      · exact div_nonneg (dirtN_nonneg (pl x) (pr x) (ml x) (mr x) hqm (hqg x) A) hpos
      · exact div_nonneg (dirtON_nonneg (ml s) (mr s) (hqg s) A) hpos

end NumbersN

/-- sources of the block delivered by `t` at `p` -/
def srcN (ph : Phys S C) : NTree C → TPos → Finset S
  | .leaf _ _, p => ph.leafSrc p
  | .node _ tp l r, p => (Finset.range tp.K).biUnion fun k =>
      srcN ph l ((false, k) :: p) ∪ srcN ph r ((true, k) :: p) ∪ ph.St p k

section EventsN

variable [Fintype S] [Fintype C]

def blkN (ph : Phys S C) :
    NTree C → TPos → (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S))
  | .leaf _ _, p => (ph.leafJ p, ph.leafD p)
  | .node x tp l r, p => nodeEvF ph tp x p (fun k => blkN ph l ((false, k) :: p))
      (fun k => blkN ph r ((true, k) :: p))

def GoodN (ph : Phys S C) (w : S → ℝ) : NTree C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract w (ph.leafSrc p) (ph.leafJ p s) (ph.leafD p s) (pi s) (mu s)
  | .node x tp l r, p => ∀ k < tp.K,
      GoodN ph w l ((false, k) :: p) ∧ GoodN ph w r ((true, k) :: p) ∧
      (∀ c, ph.Src p k c ⊆ ph.St p k) ∧
      (∀ c c', c ≠ c' → Disjoint (ph.Src p k c) (ph.Src p k c')) ∧
      StepContract w (ph.Src p k) (ph.Mc p k) tp.qm ∧
      (∀ s, StepContract w (ph.Src p k) (ph.f p k s) (tp.qg s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧ (∀ G ∈ E, G ⊆ ph.St p k) ∧
        weight w E ≤ tp.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkN ph l ((false, k) :: p)).1 x ∨
        F ∈ (blkN ph r ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkN ph l ((false, k) :: p)).2 x c) ∨
        (∃ c, F ∈ (blkN ph r ((true, k) :: p)).2 x c) ∨ F ∈ ph.Rstep p k)

end EventsN

def DisjN (ph : Phys S C) : NTree C → TPos → Prop
  | .leaf _ _, _ => True
  | .node _ tp l r, p =>
      (∀ k < tp.K, DisjN ph l ((false, k) :: p) ∧ DisjN ph r ((true, k) :: p) ∧
        Disjoint (srcN ph l ((false, k) :: p)) (srcN ph r ((true, k) :: p)) ∧
        Disjoint (srcN ph l ((false, k) :: p)) (ph.St p k) ∧
        Disjoint (srcN ph r ((true, k) :: p)) (ph.St p k)) ∧
      ∀ i j, i < j → j < tp.K →
        Disjoint (srcN ph l ((false, i) :: p) ∪ srcN ph r ((true, i) :: p) ∪ ph.St p i)
          (srcN ph l ((false, j) :: p) ∪ srcN ph r ((true, j) :: p) ∪ ph.St p j)

section MainN

variable [Fintype S] [Fintype C]

theorem tree_contract_node {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : Phys S C) :
    ∀ (t : NTree C) (p : TPos), AdmN t → GoodN ph w t p → DisjN ph t p →
      ∀ s, Contract w (srcN ph t p) ((blkN ph t p).1 s) ((blkN ph t p).2 s)
        ((numsN t).1 s) ((numsN t).2 s) := by
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _ s; exact hg s
  | node x tp l r ihl ihr =>
    intro p hadm hg hd s
    obtain ⟨hal, har, hqm, hqg, hr, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsN_nonneg l hal
    obtain ⟨pr, mr⟩ := numsN_nonneg r har
    have key := check_contract_fail hw x tp.wmin tp.K
      (fun k => srcN ph l ((false, k) :: p)) (fun k => srcN ph r ((true, k) :: p))
      (ph.St p) (ph.Src p)
      (fun k => (blkN ph l ((false, k) :: p)).1) (fun k => (blkN ph r ((true, k) :: p)).1)
      (fun k => (blkN ph l ((false, k) :: p)).2) (fun k => (blkN ph r ((true, k) :: p)).2)
      (ph.Mc p) (ph.f p) (ph.R p) (ph.Rstep p)
      (numsN l).1 (numsN r).1 (numsN l).2 (numsN r).2 tp.qm tp.qg tp.rhoStep
      (fun k hk s => ihl _ hal (hg k hk).1 (hd.1 k hk).1 s)
      (fun k hk s => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1 s)
      (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.1) (fun k hk => (hd.1 k hk).2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.2.2)
      (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1) hd.2
      (fun k hk => (hg k hk).2.2.2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.2.2)
      pl pr ml mr hqm hqg hr hrho
    have hb : blkN ph (.node x tp l r) p = nodeEvF ph tp x p
        (fun k => blkN ph l ((false, k) :: p)) (fun k => blkN ph r ((true, k) :: p)) := rfl
    rw [hb]
    by_cases hs : s = x
    · subst hs
      have e1 : (nodeEvF ph tp s p (fun k => blkN ph l ((false, k) :: p))
          (fun k => blkN ph r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (evData ((blkN ph l ((false, k) :: p)).1 s)
            ((blkN ph r ((true, k) :: p)).1 s) ((blkN ph l ((false, k) :: p)).2 s)
            ((blkN ph r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Jout tp.wmin)
            tp.K ∪ prefixEv (ph.R p) tp.K := by
        simp only [nodeEvF, if_true]
      have e2 : (nodeEvF ph tp s p (fun k => blkN ph l ((false, k) :: p))
          (fun k => blkN ph r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blkN ph l ((false, k) :: p)).1 s)
            ((blkN ph r ((true, k) :: p)).1 s) ((blkN ph l ((false, k) :: p)).2 s)
            ((blkN ph r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Dout c)
            tp.K := by
        simp only [nodeEvF, if_true]
      have e3 : (numsN (.node s tp l r)).1 s =
          junkN ((numsN l).1 s) ((numsN r).1 s) ((numsN l).2 s) ((numsN r).2 s)
            tp.qm tp.wmin / (1 - rhoN ((numsN l).1 s) ((numsN r).1 s) ((numsN l).2 s)
            ((numsN r).2 s) tp.rhoStep) + rhoN ((numsN l).1 s) ((numsN r).1 s)
            ((numsN l).2 s) ((numsN r).2 s) tp.rhoStep ^ tp.K := by
        simp only [numsN, nodeNumsF, nodeRho, if_true]
      have e4 : (numsN (.node s tp l r)).2 s =
          fun A => dirtN ((numsN l).1 s) ((numsN r).1 s) ((numsN l).2 s)
            ((numsN r).2 s) tp.qm (tp.qg s) A / (1 - rhoN ((numsN l).1 s)
            ((numsN r).1 s) ((numsN l).2 s) ((numsN r).2 s) tp.rhoStep) := by
        simp only [numsN, nodeNumsF, nodeRho, if_true]
      rw [e1, e2, e3, e4]
      exact key.1
    · have e1 : (nodeEvF ph tp x p (fun k => blkN ph l ((false, k) :: p))
          (fun k => blkN ph r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (blkN ph l ((false, k) :: p)).1 s ∪
            (blkN ph r ((true, k) :: p)).1 s) tp.K ∪ prefixEv (ph.R p) tp.K := by
        simp only [nodeEvF, hs, if_false]
      have e2 : (nodeEvF ph tp x p (fun k => blkN ph l ((false, k) :: p))
          (fun k => blkN ph r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blkN ph l ((false, k) :: p)).1 s)
            ((blkN ph r ((true, k) :: p)).1 s) ((blkN ph l ((false, k) :: p)).2 s)
            ((blkN ph r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).DoutO c)
            tp.K := by
        simp only [nodeEvF, hs, if_false]
      have e3 : (numsN (.node x tp l r)).1 s =
          ((numsN l).1 s + (numsN r).1 s) / (1 - rhoN ((numsN l).1 x) ((numsN r).1 x)
            ((numsN l).2 x) ((numsN r).2 x) tp.rhoStep) + rhoN ((numsN l).1 x)
            ((numsN r).1 x) ((numsN l).2 x) ((numsN r).2 x) tp.rhoStep ^ tp.K := by
        simp only [numsN, nodeNumsF, nodeRho, hs, if_false]
      have e4 : (numsN (.node x tp l r)).2 s =
          fun A => dirtON ((numsN l).2 s) ((numsN r).2 s) (tp.qg s) A /
            (1 - rhoN ((numsN l).1 x) ((numsN r).1 x) ((numsN l).2 x)
            ((numsN r).2 x) tp.rhoStep) := by
        simp only [numsN, nodeNumsF, nodeRho, hs, if_false]
      rw [e1, e2, e3, e4]
      exact key.2 s hs

end MainN

/-! ### Disjointness from addresses (per-node `K`) -/

omit [DecidableEq C] in
lemma mem_srcN (ph : Phys S C) {s : S} :
    ∀ (t : NTree C) (p : TPos), s ∈ srcN ph t p → ∃ a, s ∈ ph.base a ∧ p <:+ a.pos := by
  intro t
  induction t with
  | leaf pi mu => intro p h; exact ⟨.leafA p, h, List.suffix_refl p⟩
  | node x tp l r ihl ihr =>
    intro p h
    simp only [srcN, Finset.mem_biUnion, Finset.mem_union] at h
    obtain ⟨k, -, (h | h) | h⟩ := h
    · obtain ⟨a, ha, hp⟩ := ihl _ h
      exact ⟨a, ha, (List.suffix_cons _ p).trans hp⟩
    · obtain ⟨a, ha, hp⟩ := ihr _ h
      exact ⟨a, ha, (List.suffix_cons _ p).trans hp⟩
    · exact ⟨.stepA p k, h, List.suffix_refl p⟩

omit [DecidableEq C] in
lemma mem_attN (ph : Phys S C) {l r : NTree C} {p : TPos} {k : ℕ} {s : S}
    (h : s ∈ srcN ph l ((false, k) :: p) ∪ srcN ph r ((true, k) :: p) ∪ ph.St p k) :
    ∃ a, s ∈ ph.base a ∧ ((∃ d, (d, k) :: p <:+ a.pos) ∨ a = .stepA p k) := by
  simp only [Finset.mem_union] at h
  rcases h with (h | h) | h
  · obtain ⟨a, ha, hp⟩ := mem_srcN ph l _ h
    exact ⟨a, ha, Or.inl ⟨false, hp⟩⟩
  · obtain ⟨a, ha, hp⟩ := mem_srcN ph r _ h
    exact ⟨a, ha, Or.inl ⟨true, hp⟩⟩
  · exact ⟨.stepA p k, h, Or.inr rfl⟩

omit [DecidableEq C] in
theorem disj_of_baseN (ph : Phys S C)
    (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b)) :
    ∀ (t : NTree C) (p : TPos), DisjN ph t p := by
  intro t
  induction t with
  | leaf pi mu => intro p; trivial
  | node x tp l r ihl ihr =>
    intro p
    refine ⟨fun k _ => ⟨ihl _, ihr _, ?_, ?_, ?_⟩, fun i j hij _ => ?_⟩
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_srcN ph l _ h1
      obtain ⟨b, hb, hpb⟩ := mem_srcN ph r _ h2
      have hab := eq_of_mem_base hbase ha hb
      subst hab
      exact Bool.false_ne_true (sfx_eq hpa hpb).1
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_srcN ph l _ h1
      have hab := eq_of_mem_base (b := .stepA p k) hbase ha h2
      subst hab
      exact sfx_not_self hpa
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_srcN ph r _ h1
      have hab := eq_of_mem_base (b := .stepA p k) hbase ha h2
      subst hab
      exact sfx_not_self hpa
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_attN ph h1
      obtain ⟨b, hb, hpb⟩ := mem_attN ph h2
      have hab := eq_of_mem_base hbase ha hb
      subst hab
      have hne : i ≠ j := Nat.ne_of_lt hij
      rcases hpa with ⟨d, hd⟩ | rfl <;> rcases hpb with ⟨d', hd'⟩ | he
      · exact hne (sfx_eq hd hd').2
      · subst he; exact sfx_not_self hd
      · exact sfx_not_self hd'
      · exact hne (Addr.stepA.inj he).2

/-- The per-node tree theorem with disjointness from addresses. -/
theorem tree_contract_node_addr [Fintype S] [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (ph : Phys S C) (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : NTree C) (p : TPos) (hadm : AdmN t) (hg : GoodN ph w t p) :
    ∀ s, Contract w (srcN ph t p) ((blkN ph t p).1 s) ((blkN ph t p).2 s)
      ((numsN t).1 s) ((numsN t).2 s) :=
  tree_contract_node hw ph t p hadm hg (disj_of_baseN ph hbase t p)

/-- Embedding of the global-parameter trees of stage 3: every node gets the same `tp`. -/
def PTree.toN (tp : Params) : PTree C → NTree C
  | .leaf pi mu => .leaf pi mu
  | .node x l r => .node x tp (PTree.toN tp l) (PTree.toN tp r)

lemma numsN_toN [Fintype C] (tp : Params) :
    ∀ t : PTree C, numsN (PTree.toN tp t) = numsF tp t := by
  intro t
  induction t with
  | leaf pi mu => rfl
  | node x l r ihl ihr => simp only [PTree.toN, numsN, numsF, ihl, ihr]

end Stage3

#print axioms Stage3.numsN_nonneg
#print axioms Stage3.tree_contract_node
#print axioms Stage3.disj_of_baseN
#print axioms Stage3.tree_contract_node_addr
#print axioms Stage3.numsN_toN

end FTQC
