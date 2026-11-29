/-
Stage 3, part S2: induction over a purification tree.

A tree is a finite binary tree of checks. A leaf is a raw preparation with a given two-sector
contract; an internal node checks one sector `x` on the blocks delivered by its two subtrees
(left = survivor A, right = partner B). Every node may make `K` attempts, and every attempt
uses FRESH copies of both subtrees, so a node at position `p` has, for each attempt `k`,
copies of its subtrees at positions `(false, k) :: p` and `(true, k) :: p`, and its own step
at address `(p, k)`. Positions are lists read from the instance up to the root.

Theorem `tree_contract`: the block delivered at the root satisfies, in both sectors, a
contract whose numbers are computed by iterating the one-check formulas (`nums`).
Theorem `tree_contract_addr`: the same, with the disjointness structure derived from "each
leaf instance and each step instance has its own source set" (`hbase`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry

namespace FTQC

open Finset

namespace Stage3

open CoverAlgebra FilterCalculus

/-- A purification tree with leaf contracts `(π s, μ s)` per sector `s : Bool`; `node x l r`
checks sector `x`, survivor `l`, partner `r`. -/
inductive PTree (C : Type*) where
  | leaf (pi : Bool → ℝ) (mu : Bool → Finset C → ℝ) : PTree C
  | node (x : Bool) (l r : PTree C) : PTree C

/-- Position of a block instance: (side, attempt) pairs from the instance up to the root;
side `false` = survivor subtree, `true` = partner subtree. -/
abbrev TPos := List (Bool × ℕ)

/-- Global parameters: attempts per node, `w_min`, step rates, rejecting-step weight.
(The step contract is the same at every node.) -/
structure Params where
  K : ℕ
  wmin : ℕ
  qm : ℝ
  qg : Bool → ℝ
  rhoStep : ℝ

/-- The physical realization: events and sources of every leaf instance and every step
instance, indexed by position (and attempt). -/
structure Phys (S C : Type*) where
  leafJ : TPos → Bool → Finset (Finset S)
  leafD : TPos → Bool → C → Finset (Finset S)
  leafSrc : TPos → Finset S
  St : TPos → ℕ → Finset S
  Src : TPos → ℕ → C → Finset S
  Mc : TPos → ℕ → C → Finset (Finset S)
  f : TPos → ℕ → Bool → C → Finset (Finset S)
  R : TPos → ℕ → Finset (Finset S)
  Rstep : TPos → ℕ → Finset (Finset S)

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Numbers -/

section Numbers

variable [Fintype C]

/-- `ρ` of a node checking sector `x`, from the numbers `a` (survivor) and `b` (partner). -/
def nodeRho (tp : Params) (x : Bool) (a b : (Bool → ℝ) × (Bool → Finset C → ℝ)) : ℝ :=
  rhoN (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.rhoStep

/-- The one-check formulas (stage 2 `M5_check` and S1 `O_retry`). -/
noncomputable def nodeNums (tp : Params) (x : Bool) (a b : (Bool → ℝ) × (Bool → Finset C → ℝ)) :
    (Bool → ℝ) × (Bool → Finset C → ℝ) :=
  (fun s => if s = x then
      junkN (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm tp.wmin / (1 - nodeRho tp x a b)
    else (a.1 s + b.1 s) / (1 - nodeRho tp x a b),
   fun s A => if s = x then
      dirtN (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm (tp.qg x) A / (1 - nodeRho tp x a b)
    else dirtON (a.2 s) (b.2 s) (tp.qg s) A / (1 - nodeRho tp x a b))

/-- The contract numbers `(π, μ)` per sector of the block delivered by a tree. -/
noncomputable def nums (tp : Params) : PTree C → (Bool → ℝ) × (Bool → Finset C → ℝ)
  | .leaf pi mu => (pi, mu)
  | .node x l r => nodeNums tp x (nums tp l) (nums tp r)

/-- Admissibility: leaf numbers nonnegative, `ρ < 1` at every node. -/
def Adm (tp : Params) : PTree C → Prop
  | .leaf pi mu => (∀ s, 0 ≤ pi s) ∧ ∀ s A, 0 ≤ mu s A
  | .node x l r => Adm tp l ∧ Adm tp r ∧ nodeRho tp x (nums tp l) (nums tp r) < 1

theorem nums_nonneg (tp : Params) (hqm : 0 ≤ tp.qm) (hqg : ∀ s, 0 ≤ tp.qg s) :
    ∀ t : PTree C, Adm tp t → (∀ s, 0 ≤ (nums tp t).1 s) ∧ ∀ s A, 0 ≤ (nums tp t).2 s A := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node x l r ihl ihr =>
    rintro ⟨hl, hr, hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr
    have hpos : 0 ≤ 1 - nodeRho tp x (nums tp l) (nums tp r) := by linarith
    refine ⟨fun s => ?_, fun s A => ?_⟩
    · simp only [nums, nodeNums]
      split_ifs
      · exact div_nonneg (junkN_nonneg _ (pl x) (pr x) (ml x) (mr x) hqm) hpos
      · exact div_nonneg (add_nonneg (pl s) (pr s)) hpos
    · simp only [nums, nodeNums]
      split_ifs
      · exact div_nonneg (dirtN_nonneg (pl x) (pr x) (ml x) (mr x) hqm (hqg x) A) hpos
      · exact div_nonneg (dirtON_nonneg (ml s) (mr s) (hqg s) A) hpos

end Numbers

/-! ### Sources, events, hypotheses -/

/-- Sources of the block delivered by `t` at position `p`: for a node, the union over the
attempts of (survivor copy ∪ partner copy ∪ step). -/
def src (ph : Phys S C) (tp : Params) : PTree C → TPos → Finset S
  | .leaf _ _, p => ph.leafSrc p
  | .node _ l r, p => (Finset.range tp.K).biUnion fun k =>
      src ph tp l ((false, k) :: p) ∪ src ph tp r ((true, k) :: p) ∪ ph.St p k

section Events

variable [Fintype S] [Fintype C]

/-- Events of the block delivered by a node checking `x` at position `p`, given the events
`a k`, `b k` of the subtree copies of attempt `k`: the filter rule in the checked sector, the
other-sector rule otherwise, at the first non-rejected attempt. -/
def nodeEv (ph : Phys S C) (tp : Params) (x : Bool) (p : TPos)
    (a b : ℕ → (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S))) :
    (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S)) :=
  (fun s => deliv (ph.R p) (fun k => if s = x then
      (evData ((a k).1 x) ((b k).1 x) ((a k).2 x) ((b k).2 x) (ph.Mc p k)
        (ph.f p k x)).Jout tp.wmin
      else (a k).1 s ∪ (b k).1 s) tp.K,
   fun s c => deliv (ph.R p) (fun k => if s = x then
      (evData ((a k).1 x) ((b k).1 x) ((a k).2 x) ((b k).2 x) (ph.Mc p k)
        (ph.f p k x)).Dout c
      else (evData ((a k).1 s) ((b k).1 s) ((a k).2 s) ((b k).2 s) (ph.Mc p k)
        (ph.f p k s)).DoutO c) tp.K)

/-- (junk flag, dirty sets) per sector of the block delivered by `t` at position `p`. -/
def blk (ph : Phys S C) (tp : Params) :
    PTree C → TPos → (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S))
  | .leaf _ _, p => (ph.leafJ p, ph.leafD p)
  | .node x l r, p => nodeEv ph tp x p (fun k => blk ph tp l ((false, k) :: p))
      (fun k => blk ph tp r ((true, k) :: p))

/-- Probabilistic and deterministic hypotheses at every instance (no disjointness): leaf
contracts; step locality and step contracts; the rejecting-step cover; the acceptance rule
(rejection only if a checked-sector flag is on, a checked-sector coordinate is dirty in
either input, or the rejecting step event occurs). -/
def Good (ph : Phys S C) (tp : Params) (w : S → ℝ) : PTree C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract w (ph.leafSrc p) (ph.leafJ p s) (ph.leafD p s) (pi s) (mu s)
  | .node x l r, p => ∀ k < tp.K,
      Good ph tp w l ((false, k) :: p) ∧ Good ph tp w r ((true, k) :: p) ∧
      (∀ c, ph.Src p k c ⊆ ph.St p k) ∧
      (∀ c c', c ≠ c' → Disjoint (ph.Src p k c) (ph.Src p k c')) ∧
      StepContract w (ph.Src p k) (ph.Mc p k) tp.qm ∧
      (∀ s, StepContract w (ph.Src p k) (ph.f p k s) (tp.qg s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧ (∀ G ∈ E, G ⊆ ph.St p k) ∧
        weight w E ≤ tp.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blk ph tp l ((false, k) :: p)).1 x ∨
        F ∈ (blk ph tp r ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blk ph tp l ((false, k) :: p)).2 x c) ∨
        (∃ c, F ∈ (blk ph tp r ((true, k) :: p)).2 x c) ∨ F ∈ ph.Rstep p k)

end Events

/-- The disjointness structure: sibling subtree copies disjoint, step disjoint from both,
different attempts of a node disjoint. -/
def Disj (ph : Phys S C) (tp : Params) : PTree C → TPos → Prop
  | .leaf _ _, _ => True
  | .node _ l r, p =>
      (∀ k < tp.K, Disj ph tp l ((false, k) :: p) ∧ Disj ph tp r ((true, k) :: p) ∧
        Disjoint (src ph tp l ((false, k) :: p)) (src ph tp r ((true, k) :: p)) ∧
        Disjoint (src ph tp l ((false, k) :: p)) (ph.St p k) ∧
        Disjoint (src ph tp r ((true, k) :: p)) (ph.St p k)) ∧
      ∀ i j, i < j → j < tp.K →
        Disjoint (src ph tp l ((false, i) :: p) ∪ src ph tp r ((true, i) :: p) ∪ ph.St p i)
          (src ph tp l ((false, j) :: p) ∪ src ph tp r ((true, j) :: p) ∪ ph.St p j)

/-! ### The tree theorem -/

section Main

variable [Fintype S] [Fintype C]

lemma blk_node (ph : Phys S C) (tp : Params) (x : Bool) (l r : PTree C) (p : TPos) :
    blk ph tp (.node x l r) p = nodeEv ph tp x p (fun k => blk ph tp l ((false, k) :: p))
      (fun k => blk ph tp r ((true, k) :: p)) := rfl

theorem tree_contract {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (tp : Params) (hqm : 0 ≤ tp.qm)
    (hqg : ∀ s, 0 ≤ tp.qg s) (hr : 0 ≤ tp.rhoStep) (ph : Phys S C) :
    ∀ (t : PTree C) (p : TPos), Adm tp t → Good ph tp w t p → Disj ph tp t p →
      ∀ s, Contract w (src ph tp t p) ((blk ph tp t p).1 s) ((blk ph tp t p).2 s)
        ((nums tp t).1 s) ((nums tp t).2 s) := by
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _ s; exact hg s
  | node x l r ihl ihr =>
    intro p hadm hg hd s
    obtain ⟨hal, har, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := nums_nonneg tp hqm hqg l hal
    obtain ⟨pr, mr⟩ := nums_nonneg tp hqm hqg r har
    have key := check_contract hw x tp.wmin tp.K
      (fun k => src ph tp l ((false, k) :: p)) (fun k => src ph tp r ((true, k) :: p))
      (ph.St p) (ph.Src p)
      (fun k => (blk ph tp l ((false, k) :: p)).1) (fun k => (blk ph tp r ((true, k) :: p)).1)
      (fun k => (blk ph tp l ((false, k) :: p)).2) (fun k => (blk ph tp r ((true, k) :: p)).2)
      (ph.Mc p) (ph.f p) (ph.R p) (ph.Rstep p)
      (nums tp l).1 (nums tp r).1 (nums tp l).2 (nums tp r).2 tp.qm tp.qg tp.rhoStep
      (fun k hk s => ihl _ hal (hg k hk).1 (hd.1 k hk).1 s)
      (fun k hk s => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1 s)
      (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.1) (fun k hk => (hd.1 k hk).2.2.2.1)
      (fun k hk => (hd.1 k hk).2.2.2.2)
      (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1) hd.2
      (fun k hk => (hg k hk).2.2.2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2.2.2)
      pl pr ml mr hqm hqg hr hrho
    rw [blk_node]
    by_cases hs : s = x
    · subst hs
      have e1 : (nodeEv ph tp s p (fun k => blk ph tp l ((false, k) :: p))
          (fun k => blk ph tp r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (evData ((blk ph tp l ((false, k) :: p)).1 s)
            ((blk ph tp r ((true, k) :: p)).1 s) ((blk ph tp l ((false, k) :: p)).2 s)
            ((blk ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Jout tp.wmin)
            tp.K := by
        simp only [nodeEv, if_true]
      have e2 : (nodeEv ph tp s p (fun k => blk ph tp l ((false, k) :: p))
          (fun k => blk ph tp r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blk ph tp l ((false, k) :: p)).1 s)
            ((blk ph tp r ((true, k) :: p)).1 s) ((blk ph tp l ((false, k) :: p)).2 s)
            ((blk ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).Dout c)
            tp.K := by
        simp only [nodeEv, if_true]
      have e3 : (nums tp (.node s l r)).1 s =
          junkN ((nums tp l).1 s) ((nums tp r).1 s) ((nums tp l).2 s) ((nums tp r).2 s)
            tp.qm tp.wmin / (1 - rhoN ((nums tp l).1 s) ((nums tp r).1 s) ((nums tp l).2 s)
            ((nums tp r).2 s) tp.rhoStep) := by
        simp only [nums, nodeNums, nodeRho, if_true]
      have e4 : (nums tp (.node s l r)).2 s =
          fun A => dirtN ((nums tp l).1 s) ((nums tp r).1 s) ((nums tp l).2 s)
            ((nums tp r).2 s) tp.qm (tp.qg s) A / (1 - rhoN ((nums tp l).1 s)
            ((nums tp r).1 s) ((nums tp l).2 s) ((nums tp r).2 s) tp.rhoStep) := by
        simp only [nums, nodeNums, nodeRho, if_true]
      rw [e1, e2, e3, e4]
      exact key.1
    · have e1 : (nodeEv ph tp x p (fun k => blk ph tp l ((false, k) :: p))
          (fun k => blk ph tp r ((true, k) :: p))).1 s =
          deliv (ph.R p) (fun k => (blk ph tp l ((false, k) :: p)).1 s ∪
            (blk ph tp r ((true, k) :: p)).1 s) tp.K := by
        simp only [nodeEv, hs, if_false]
      have e2 : (nodeEv ph tp x p (fun k => blk ph tp l ((false, k) :: p))
          (fun k => blk ph tp r ((true, k) :: p))).2 s =
          fun c => deliv (ph.R p) (fun k => (evData ((blk ph tp l ((false, k) :: p)).1 s)
            ((blk ph tp r ((true, k) :: p)).1 s) ((blk ph tp l ((false, k) :: p)).2 s)
            ((blk ph tp r ((true, k) :: p)).2 s) (ph.Mc p k) (ph.f p k s)).DoutO c)
            tp.K := by
        simp only [nodeEv, hs, if_false]
      have e3 : (nums tp (.node x l r)).1 s =
          ((nums tp l).1 s + (nums tp r).1 s) / (1 - rhoN ((nums tp l).1 x) ((nums tp r).1 x)
            ((nums tp l).2 x) ((nums tp r).2 x) tp.rhoStep) := by
        simp only [nums, nodeNums, nodeRho, hs, if_false]
      have e4 : (nums tp (.node x l r)).2 s =
          fun A => dirtON ((nums tp l).2 s) ((nums tp r).2 s) (tp.qg s) A /
            (1 - rhoN ((nums tp l).1 x) ((nums tp r).1 x) ((nums tp l).2 x)
            ((nums tp r).2 x) tp.rhoStep) := by
        simp only [nums, nodeNums, nodeRho, hs, if_false]
      rw [e1, e2, e3, e4]
      exact key.2 s hs

omit [DecidableEq C] [Fintype C] in
/-- Probability form at the root (stage-1 L1 applied to the root contract). -/
theorem Contract.pr {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    {T : Finset S} {J : Finset (Finset S)} {D : C → Finset (Finset S)} {pi : ℝ}
    {mu : Finset C → ℝ} (h : Contract w T J D pi mu) :
    Pr P J ≤ pi ∧ ∀ A : Finset C, A.Nonempty → Pr P (momEv J D A) ≤ mu A := by
  refine ⟨?_, fun A hA => ?_⟩
  · obtain ⟨E, h1, -, h3⟩ := h.1
    exact (L1_cover_bound hP hLS h1).trans h3
  · obtain ⟨E, h1, -, h3⟩ := h.2 A hA
    exact (L1_cover_bound hP hLS h1).trans h3

end Main

/-! ### Disjointness from "every instance has its own sources" -/

/-- Addresses of the elementary pieces: a leaf instance at a position, the step of attempt `k`
of the node instance at a position. -/
inductive Addr where
  | leafA (p : TPos) : Addr
  | stepA (p : TPos) (k : ℕ) : Addr

def Addr.pos : Addr → TPos
  | .leafA p => p
  | .stepA p _ => p

/-- The source set of an address. -/
def Phys.base (ph : Phys S C) : Addr → Finset S
  | .leafA p => ph.leafSrc p
  | .stepA p k => ph.St p k

omit [DecidableEq C] in
lemma mem_src (ph : Phys S C) (tp : Params) {s : S} :
    ∀ (t : PTree C) (p : TPos), s ∈ src ph tp t p → ∃ a, s ∈ ph.base a ∧ p <:+ a.pos := by
  intro t
  induction t with
  | leaf pi mu => intro p h; exact ⟨.leafA p, h, List.suffix_refl p⟩
  | node x l r ihl ihr =>
    intro p h
    simp only [src, Finset.mem_biUnion, Finset.mem_union] at h
    obtain ⟨k, -, (h | h) | h⟩ := h
    · obtain ⟨a, ha, hp⟩ := ihl _ h
      exact ⟨a, ha, (List.suffix_cons _ p).trans hp⟩
    · obtain ⟨a, ha, hp⟩ := ihr _ h
      exact ⟨a, ha, (List.suffix_cons _ p).trans hp⟩
    · exact ⟨.stepA p k, h, List.suffix_refl p⟩

lemma sfx_eq {p q : TPos} {d d' : Bool} {i j : ℕ} (h1 : (d, i) :: p <:+ q)
    (h2 : (d', j) :: p <:+ q) : d = d' ∧ i = j := by
  have h := (List.suffix_of_suffix_length_le h1 h2 (by simp)).eq_of_length (by simp)
  simp only [List.cons.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.1, h.1.2⟩

lemma sfx_not_self {p : TPos} {e : Bool × ℕ} : ¬ (e :: p <:+ p) := fun h => by
  have := h.length_le
  simp at this

omit [DecidableEq S] [DecidableEq C] in
lemma eq_of_mem_base {ph : Phys S C}
    (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b))
    {a b : Addr} {s : S} (ha : s ∈ ph.base a) (hb : s ∈ ph.base b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.mp (hbase a b h) ha hb

omit [DecidableEq C] in
lemma mem_att (ph : Phys S C) (tp : Params) {l r : PTree C} {p : TPos} {k : ℕ} {s : S}
    (h : s ∈ src ph tp l ((false, k) :: p) ∪ src ph tp r ((true, k) :: p) ∪ ph.St p k) :
    ∃ a, s ∈ ph.base a ∧ ((∃ d, (d, k) :: p <:+ a.pos) ∨ a = .stepA p k) := by
  simp only [Finset.mem_union] at h
  rcases h with (h | h) | h
  · obtain ⟨a, ha, hp⟩ := mem_src ph tp l _ h
    exact ⟨a, ha, Or.inl ⟨false, hp⟩⟩
  · obtain ⟨a, ha, hp⟩ := mem_src ph tp r _ h
    exact ⟨a, ha, Or.inl ⟨true, hp⟩⟩
  · exact ⟨.stepA p k, h, Or.inr rfl⟩

omit [DecidableEq C] in
theorem disj_of_base (ph : Phys S C) (tp : Params)
    (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b)) :
    ∀ (t : PTree C) (p : TPos), Disj ph tp t p := by
  intro t
  induction t with
  | leaf pi mu => intro p; trivial
  | node x l r ihl ihr =>
    intro p
    refine ⟨fun k _ => ⟨ihl _, ihr _, ?_, ?_, ?_⟩, fun i j hij _ => ?_⟩
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_src ph tp l _ h1
      obtain ⟨b, hb, hpb⟩ := mem_src ph tp r _ h2
      have hab := eq_of_mem_base hbase ha hb
      subst hab
      exact Bool.false_ne_true (sfx_eq hpa hpb).1
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_src ph tp l _ h1
      have hab := eq_of_mem_base (b := .stepA p k) hbase ha h2
      subst hab
      exact sfx_not_self hpa
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_src ph tp r _ h1
      have hab := eq_of_mem_base (b := .stepA p k) hbase ha h2
      subst hab
      exact sfx_not_self hpa
    · rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨a, ha, hpa⟩ := mem_att ph tp h1
      obtain ⟨b, hb, hpb⟩ := mem_att ph tp h2
      have hab := eq_of_mem_base hbase ha hb
      subst hab
      have hne : i ≠ j := Nat.ne_of_lt hij
      rcases hpa with ⟨d, hd⟩ | rfl <;> rcases hpb with ⟨d', hd'⟩ | he
      · exact hne (sfx_eq hd hd').2
      · subst he; exact sfx_not_self hd
      · exact sfx_not_self hd'
      · exact hne (Addr.stepA.inj he).2

/-- The tree theorem with the disjointness structure derived from the address condition:
distinct addresses (leaf instances, step instances) have disjoint source sets. Addresses
that are not instances of `t` may be given the empty set. -/
theorem tree_contract_addr [Fintype S] [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (tp : Params) (hqm : 0 ≤ tp.qm) (hqg : ∀ s, 0 ≤ tp.qg s) (hr : 0 ≤ tp.rhoStep)
    (ph : Phys S C) (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : PTree C) (p : TPos) (hadm : Adm tp t) (hg : Good ph tp w t p) :
    ∀ s, Contract w (src ph tp t p) ((blk ph tp t p).1 s) ((blk ph tp t p).2 s)
      ((nums tp t).1 s) ((nums tp t).2 s) :=
  tree_contract hw tp hqm hqg hr ph t p hadm hg (disj_of_base ph tp hbase t p)

/-! ### The uniform complete binary tree -/

/-- Complete binary tree of depth `h`, the same leaf contract everywhere, sector `sec i`
checked at height `i + 1`. -/
def complete (sec : ℕ → Bool) (pi : Bool → ℝ) (mu : Bool → Finset C → ℝ) : ℕ → PTree C
  | 0 => .leaf pi mu
  | h + 1 => .node (sec h) (complete sec pi mu h) (complete sec pi mu h)

/-- For the complete tree the numbers are the iterates of the one-check map with equal
inputs. -/
lemma nums_complete [Fintype C] (tp : Params) (sec : ℕ → Bool) (pi : Bool → ℝ)
    (mu : Bool → Finset C → ℝ) (h : ℕ) :
    nums tp (complete sec pi mu (h + 1)) =
      nodeNums tp (sec h) (nums tp (complete sec pi mu h)) (nums tp (complete sec pi mu h)) :=
  rfl

end Stage3

#print axioms Stage3.nums_nonneg
#print axioms Stage3.tree_contract
#print axioms Stage3.disj_of_base
#print axioms Stage3.tree_contract_addr
#print axioms Stage3.Contract.pr

end FTQC
