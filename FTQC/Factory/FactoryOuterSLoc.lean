/-
Stage 11S, part 1: the finite description of an outer purification tree (its outer locations
`OLoc`, its inner readings `ORd`, its inner events `OEv`), the symbolic location type
`SLoc = OLoc ⊕ (ORd × Loc)` with the ONE injectivity hypothesis `InjT`, the sources of a reading
(`R1f_sub`, `R1f_sector`), columns, coordinates and addresses of symbolic locations, and the
disjointness tool `disj_Cv` used by every disjointness proof of this stage.

* `oLocs t p`: leaf at `p`: every class `(k, b)`, `k < 54`, `b : Bool`, coordinate `i`
  (756 per leaf; 525 are used by the leaf model, the other 231 occur in the region `leafT` of
  stage 11A through `locsL p (range 40)`, which ranges over both roles of every op); node at `p`:
  for every attempt `a < K` the subtrees at `(false, a) :: p`, `(true, a) :: p` and the step
  classes `(2,F) (3,T) (4,F) (4,T) (5,F) (5,T)` at every column and coordinate (294 per attempt).
* `oRds t p`: leaf: the readings of ops `0..6` (NEW) and `26..53` (EC) (35 per leaf); node: the
  subtrees and the readings of ops 4, 5 at every column (14 per attempt).
* `oEvs t p`: leaf: the EC events of ops `26..53` (28 per leaf); node: the events of ops 3, 4, 5
  at every column (21 per attempt).
* `TLs kind2 t : Finset SLoc`: `inl o` for `o ∈ oLocs t []`, `inr (r, ℓ)` for `r ∈ oRds t []`,
  `ℓ ∈ locs (treeOf (kindO kind2 r)) []`.
* `X.InjT t`: `X.emb` (= `embO` on `inl`, `embA` on `inr`) is injective on `TLs`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeNode
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Shared.SharedTwoG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Steane.SteaneInstance
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerGood
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf
import FTQC.Factory.FactoryOuterModel
import FTQC.Factory.FactoryOuterStep
import FTQC.Factory.FactoryOuterTree
import FTQC.Factory.FactoryOuterPack
import FTQC.Factory.FactoryOuterGood

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-! ## 1. The finite description of a tree -/

/-- the location classes of the check step that the step model uses -/
def stepCls : List (ℕ × Bool) := [(2, false), (3, true), (4, false), (4, true), (5, false), (5, true)]

/-- outer locations of the leaf at `p`: every class of the 54 ops, every coordinate -/
def leafOLocs (p : TPos) : Finset OLoc :=
  ((range 54 ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset (Fin 7))).image
    fun x => OLoc.leaf p x.1 x.2

/-- outer locations of attempt `a` of the check at `p` -/
def stepOLocs (p : TPos) (a : ℕ) : Finset OLoc :=
  ((stepCls.toFinset ×ˢ (univ : Finset (Fin 7))) ×ˢ (univ : Finset (Fin 7))).image
    fun x => OLoc.step p a x.1.1 x.1.2 x.2

/-- inner readings of the leaf at `p`: NEW (ops 0..6) and EC (ops 26..53) -/
def leafRds (p : TPos) : Finset ORd := (range 7 ∪ Ico 26 54).image (ORd.leaf p)

/-- inner readings of attempt `a` of the check at `p`: ECa (op 4), ECb (op 5), every column -/
def stepRds (p : TPos) (a : ℕ) : Finset ORd :=
  (({4, 5} : Finset ℕ) ×ˢ (univ : Finset (Fin 7))).image fun x => ORd.step p a x.1 x.2

/-- inner events of the leaf at `p`: the EC events of ops 26..53 -/
def leafEvs (p : TPos) : Finset OEv := (Ico 26 54).image (OEv.leaf p)

/-- inner events of attempt `a` of the check at `p`: ops 3 (measurement), 4, 5, every column -/
def stepEvs (p : TPos) (a : ℕ) : Finset OEv :=
  (({3, 4, 5} : Finset ℕ) ×ˢ (univ : Finset (Fin 7))).image fun x => OEv.step p a x.1 x.2

attribute [irreducible] leafOLocs stepOLocs leafRds stepRds leafEvs stepEvs

/-- **outer locations of the tree `t` placed at `p`** -/
def oLocs : T2T → TPos → Finset OLoc
  | .leaf _ _, p => leafOLocs p
  | .node _ np l r, p => (range np.K).biUnion fun a =>
      oLocs l ((false, a) :: p) ∪ oLocs r ((true, a) :: p) ∪ stepOLocs p a

/-- **inner readings of the tree `t` placed at `p`** -/
def oRds : T2T → TPos → Finset ORd
  | .leaf _ _, p => leafRds p
  | .node _ np l r, p => (range np.K).biUnion fun a =>
      oRds l ((false, a) :: p) ∪ oRds r ((true, a) :: p) ∪ stepRds p a

/-- **inner events of the tree `t` placed at `p`** -/
def oEvs : T2T → TPos → Finset OEv
  | .leaf _ _, p => leafEvs p
  | .node _ np l r, p => (range np.K).biUnion fun a =>
      oEvs l ((false, a) :: p) ∪ oEvs r ((true, a) :: p) ∪ stepEvs p a

/-- symbolic locations: outer locations, and (reading, location of its inner tree) -/
abbrev SLoc := OLoc ⊕ (ORd × Loc)

/-- **the symbolic locations of the tree `t`** (root at `[]`) -/
noncomputable def TLs (kind2 : Bool) (t : T2T) : Finset SLoc :=
  (oLocs t []).image Sum.inl ∪ (oRds t []).biUnion fun r =>
    (locs (treeOf (kindO kind2 r)) []).image fun ℓ => Sum.inr (r, ℓ)

lemma mem_leafOLocs {p : TPos} {o : OLoc} :
    o ∈ leafOLocs p ↔ ∃ κ i, κ.1 < 54 ∧ o = .leaf p κ i := by
  simp only [leafOLocs, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨⟨k, b⟩, i⟩, h, rfl⟩; exact ⟨(k, b), i, h, rfl⟩
  · rintro ⟨⟨k, b⟩, i, h, rfl⟩; exact ⟨⟨⟨k, b⟩, i⟩, h, rfl⟩

lemma mem_stepOLocs {p : TPos} {a : ℕ} {o : OLoc} :
    o ∈ stepOLocs p a ↔ ∃ κ c i, κ ∈ stepCls ∧ o = .step p a κ c i := by
  simp only [stepOLocs, Finset.mem_image, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨⟨κ, c⟩, i⟩, h, rfl⟩; exact ⟨κ, c, i, h, rfl⟩
  · rintro ⟨κ, c, i, h, rfl⟩; exact ⟨⟨⟨κ, c⟩, i⟩, h, rfl⟩

lemma mem_leafRds {p : TPos} {r : ORd} :
    r ∈ leafRds p ↔ ∃ k, (k < 7 ∨ (26 ≤ k ∧ k < 54)) ∧ r = .leaf p k := by
  simp only [leafRds, Finset.mem_image, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨k, h, rfl⟩

lemma mem_stepRds {p : TPos} {a : ℕ} {r : ORd} :
    r ∈ stepRds p a ↔ ∃ j c, (j = 4 ∨ j = 5) ∧ r = .step p a j c := by
  simp only [stepRds, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨j, c⟩, h, rfl⟩; exact ⟨j, c, h, rfl⟩
  · rintro ⟨j, c, h, rfl⟩; exact ⟨⟨j, c⟩, h, rfl⟩

lemma mem_leafEvs {p : TPos} {e : OEv} :
    e ∈ leafEvs p ↔ ∃ k, 26 ≤ k ∧ k < 54 ∧ e = .leaf p k := by
  simp only [leafEvs, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, h1, h2, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩

lemma mem_stepEvs {p : TPos} {a : ℕ} {e : OEv} :
    e ∈ stepEvs p a ↔ ∃ j c, (j = 3 ∨ j = 4 ∨ j = 5) ∧ e = .step p a j c := by
  simp only [stepEvs, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨j, c⟩, h, rfl⟩; exact ⟨j, c, h, rfl⟩
  · rintro ⟨j, c, h, rfl⟩; exact ⟨⟨j, c⟩, h, rfl⟩

/-! ## 2. Subtrees: their locations, readings and events are the tree's -/

section Sub

variable {α : Type*} [DecidableEq α]

/-- a generic tree-indexed family of finsets with the recursion of `oLocs` -/
lemma sub_subRG (G : T2T → TPos → Finset α)
    (hG : ∀ x np l r p, ∀ a < np.K, ∀ d : Bool,
      G (if d then r else l) ((d, a) :: p) ⊆ G (.node x np l r) p) :
    ∀ (q : List (Bool × ℕ)) (t t' : T2T) (p0 : TPos), subAtRG t q = some t' →
      G t' (q.reverse ++ p0) ⊆ G t p0 := by
  intro q
  induction q with
  | nil => intro t t' p0 h; simp [subAtRG] at h; subst h; simp
  | cons dk q ih =>
    intro t t' p0 h
    obtain ⟨d, k⟩ := dk
    cases t with
    | leaf pi mu => simp [subAtRG, childG] at h
    | node x np l r =>
      simp only [subAtRG, childG] at h
      by_cases hk : k < np.K
      · rw [if_pos hk] at h
        simp only [Option.bind_some] at h
        have := ih _ t' ((d, k) :: p0) h
        rw [List.reverse_cons, List.append_assoc]
        exact this.trans (hG x np l r p0 k hk d)
      · rw [if_neg hk] at h; simp at h

lemma sub_subAtG (G : T2T → TPos → Finset α)
    (hG : ∀ x np l r p, ∀ a < np.K, ∀ d : Bool,
      G (if d then r else l) ((d, a) :: p) ⊆ G (.node x np l r) p)
    {t t' : T2T} {p : TPos} (h : subAtG t p = some t') : G t' p ⊆ G t [] := by
  have := sub_subRG G hG p.reverse t t' [] h
  simpa using this

end Sub

lemma oLocs_child (x : Bool) (np : ParamsG (Fin 7)) (l r : T2T) (p : TPos) (a : ℕ) (ha : a < np.K)
    (d : Bool) : oLocs (if d then r else l) ((d, a) :: p) ⊆ oLocs (.node x np l r) p := by
  intro o ho
  simp only [oLocs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  refine ⟨a, ha, Or.inl ?_⟩
  cases d
  · exact Or.inl ho
  · exact Or.inr ho

lemma oRds_child (x : Bool) (np : ParamsG (Fin 7)) (l r : T2T) (p : TPos) (a : ℕ) (ha : a < np.K)
    (d : Bool) : oRds (if d then r else l) ((d, a) :: p) ⊆ oRds (.node x np l r) p := by
  intro o ho
  simp only [oRds, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  refine ⟨a, ha, Or.inl ?_⟩
  cases d
  · exact Or.inl ho
  · exact Or.inr ho

lemma oEvs_child (x : Bool) (np : ParamsG (Fin 7)) (l r : T2T) (p : TPos) (a : ℕ) (ha : a < np.K)
    (d : Bool) : oEvs (if d then r else l) ((d, a) :: p) ⊆ oEvs (.node x np l r) p := by
  intro o ho
  simp only [oEvs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  refine ⟨a, ha, Or.inl ?_⟩
  cases d
  · exact Or.inl ho
  · exact Or.inr ho

lemma oLocs_sub {t t' : T2T} {p : TPos} (h : subAtG t p = some t') : oLocs t' p ⊆ oLocs t [] :=
  sub_subAtG oLocs oLocs_child h

lemma oRds_sub {t t' : T2T} {p : TPos} (h : subAtG t p = some t') : oRds t' p ⊆ oRds t [] :=
  sub_subAtG oRds oRds_child h

lemma oEvs_sub {t t' : T2T} {p : TPos} (h : subAtG t p = some t') : oEvs t' p ⊆ oEvs t [] :=
  sub_subAtG oEvs oEvs_child h

lemma stepOLocs_sub {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (h : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) :
    stepOLocs p a ⊆ oLocs t [] := by
  refine fun o ho => oLocs_sub h ?_
  simp only [oLocs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact ⟨a, ha, Or.inr ho⟩

lemma stepRds_sub {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (h : subAtG t p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) :
    stepRds p a ⊆ oRds t [] := by
  refine fun o ho => oRds_sub h ?_
  simp only [oRds, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact ⟨a, ha, Or.inr ho⟩

lemma leafOLocs_sub {t : T2T} {p : TPos} {pi : Bool → ℝ}
    {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ} (h : subAtG t p = some (.leaf pi mu)) :
    leafOLocs p ⊆ oLocs t [] := oLocs_sub h

lemma leafRds_sub {t : T2T} {p : TPos} {pi : Bool → ℝ}
    {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ} (h : subAtG t p = some (.leaf pi mu)) :
    leafRds p ⊆ oRds t [] := oRds_sub h

/-- **the events of the tree**: a leaf EC event at a leaf position, or a step event (ops 3, 4,
5) of an existing attempt of a node -/
theorem mem_oEvs {t : T2T} {e : OEv} (he : e ∈ oEvs t []) :
    (∃ p pi mu k, subAtG t p = some (.leaf pi mu) ∧ 26 ≤ k ∧ k < 54 ∧ e = .leaf p k) ∨
    (∃ p x np l r a j c, subAtG t p = some (.node x np l r) ∧ a < np.K ∧
      (j = 3 ∨ j = 4 ∨ j = 5) ∧ e = .step p a j c) := by
  have key : ∀ (t' : T2T) (q : TPos), subAtG t q = some t' → e ∈ oEvs t' q →
      (∃ p pi mu k, subAtG t p = some (.leaf pi mu) ∧ 26 ≤ k ∧ k < 54 ∧ e = .leaf p k) ∨
      (∃ p x np l r a j c, subAtG t p = some (.node x np l r) ∧ a < np.K ∧
        (j = 3 ∨ j = 4 ∨ j = 5) ∧ e = .step p a j c) := by
    intro t'
    induction t' with
    | leaf pi mu =>
      intro q hq h
      obtain ⟨k, h1, h2, rfl⟩ := mem_leafEvs.mp h
      exact Or.inl ⟨q, pi, mu, k, hq, h1, h2, rfl⟩
    | node x np l r ihl ihr =>
      intro q hq h
      simp only [oEvs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union] at h
      obtain ⟨a, ha, (h | h) | h⟩ := h
      · exact ihl _ (by simpa using subAtG_child hq ha false) h
      · exact ihr _ (by simpa using subAtG_child hq ha true) h
      · obtain ⟨j, c, hj, rfl⟩ := mem_stepEvs.mp h
        exact Or.inr ⟨q, x, np, l, r, a, j, c, hq, ha, hj, rfl⟩
  exact key t [] rfl he

/-! ## 3. Positions, coordinates, columns, addresses of symbolic locations -/

/-- position of an outer location -/
def OLoc.pos : OLoc → TPos
  | .leaf p _ _ => p
  | .step p _ _ _ _ => p

/-- inner coordinate of an outer location -/
def OLoc.coord : OLoc → Fin 7
  | .leaf _ _ i => i
  | .step _ _ _ _ i => i

/-- position of a reading -/
def ORd.pos : ORd → TPos
  | .leaf p _ => p
  | .step p _ _ _ => p

/-- the column of an EC op `26..53` of the leaf program (its block) -/
def kcol (k : ℕ) : Option (Fin 7) :=
  if 26 ≤ k ∧ k < 54 then some ⟨(k - 26) % 7, Nat.mod_lt _ (by norm_num)⟩ else none

theorem kcol_r2 (s : Bool) (c : Fin 7) : kcol (r2 s c) = some c := by
  unfold kcol r2
  rw [if_pos (by cases s <;> simp <;> omega)]
  congr 1
  apply Fin.ext
  cases s <;> simp <;> omega

/-- column of an outer location (`none` for the leaf encoder) -/
def OLoc.col : OLoc → Option (Fin 7)
  | .leaf _ κ _ => kcol κ.1
  | .step _ _ _ c _ => some c

/-- column of a reading (`none` for the NEW data ancillas of a leaf) -/
def ORd.col : ORd → Option (Fin 7)
  | .leaf _ k => kcol k
  | .step _ _ _ c => some c

/-- column of a symbolic location -/
def scol : SLoc → Option (Fin 7)
  | .inl o => o.col
  | .inr q => q.1.col

/-- the address (`SAddr`) of op `k` of the leaf at `p`: old (ops `< 40`) or latest step at the
block of the second-round EC -/
def kaddr (p : TPos) (k : ℕ) : SAddr (Fin 7) :=
  if k < 40 then .leafO p else .leafL p ⟨(k - 26) % 7, Nat.mod_lt _ (by norm_num)⟩

theorem kaddr_r2 : ∀ (p : TPos) (s : Bool) (c : Fin 7), kaddr p (r2 s c) = .leafL p c := by
  intro p s c
  unfold kaddr r2
  rw [if_neg (by cases s <;> simp <;> omega)]
  congr 1
  apply Fin.ext
  cases s <;> simp <;> omega

/-- address of an outer location -/
def OLoc.addr : OLoc → SAddr (Fin 7)
  | .leaf p κ _ => kaddr p κ.1
  | .step p a κ c _ => if κ.1 = 2 ∨ κ.1 = 3 then .stepO p a else .stepF p a c

/-- address of a reading -/
def ORd.addr : ORd → SAddr (Fin 7)
  | .leaf p k => kaddr p k
  | .step p a _ c => .stepF p a c

/-- address of a symbolic location -/
def saddr : SLoc → SAddr (Fin 7)
  | .inl o => o.addr
  | .inr q => q.1.addr

/-! ## 4. The embedding and the injectivity hypothesis -/

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

/-- the embedding of the symbolic locations -/
def emb : SLoc → S
  | .inl o => X.embO o
  | .inr q => X.embA q.1 q.2

/-- **The injectivity hypothesis**: one injective embedding of the tree's locations (outer
locations and the locations of the inner tree of every reading). -/
def InjT (t : T2T) : Prop := Set.InjOn X.emb (TLs X.kind2 t : Set SLoc)

/-- the embedding restricted to the finite type of the tree's symbolic locations -/
noncomputable def embT (t : T2T) (h : X.InjT t) : ↥(TLs X.kind2 t) ↪ S :=
  ⟨fun x => X.emb x.1, fun a b hab => Subtype.ext (h a.2 b.2 hab)⟩

/-! ## 5. The sources of a reading (item 2) -/

lemma srcN_physT_sub (kind : Bool) (e : Loc → S) (adv : Finset S → S → V) (t : T7) :
    ∀ (t' : T7) (p : TPos), srcN (physT kind e adv t) t' p ⊆ (locs t []).image e := by
  classical
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p
    show ((locs t []).filter fun ℓ => ∃ j, ℓ = .leaf p j).image e ⊆ _
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  | node x tp l r ihl ihr =>
    intro p
    show ((Finset.range tp.K).biUnion fun k =>
      srcN (physT kind e adv t) l ((false, k) :: p) ∪ srcN (physT kind e adv t) r ((true, k) :: p) ∪
        (physT kind e adv t).St p k) ⊆ _
    refine Finset.biUnion_subset.mpr fun k _ => Finset.union_subset
      (Finset.union_subset (ihl _) (ihr _)) ?_
    show ((locs t []).filter fun ℓ => ℓ ∈ stepLocs p k).image e ⊆ _
    exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- **The sources of a reading lie in the image of its inner tree's locations.** -/
theorem R1f_sub (q : ORd × Bool) :
    R1f X.kA X.embA X.adv q ⊆ (locs (treeOf (X.kA q.1)) []).image (X.embA q.1) :=
  srcN_physT_sub _ _ _ _ _ _

/-- **The two sector-readings of one ancilla have the same sources.** -/
theorem R1f_sector (r : ORd) (s s' : Bool) :
    R1f X.kA X.embA X.adv (r, s) = R1f X.kA X.embA X.adv (r, s') := rfl

/-! ## 6. Covers by symbolic locations and the disjointness tool -/

/-- `A` is covered by images of symbolic locations of the tree with property `P` -/
def Cv (t : T2T) (P : SLoc → Prop) (A : Finset S) : Prop :=
  ∀ y ∈ A, ∃ x ∈ TLs X.kind2 t, P x ∧ X.emb x = y

variable {X}

/-- **Disjointness from injectivity.** -/
theorem disj_Cv {t : T2T} (hinj : X.InjT t) {P Q : SLoc → Prop} {A B : Finset S}
    (hA : X.Cv t P A) (hB : X.Cv t Q B) (hPQ : ∀ x, P x → Q x → False) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  obtain ⟨x, hx, hP, rfl⟩ := hA y hyA
  obtain ⟨x', hx', hQ, he⟩ := hB _ hyB
  have : x' = x := hinj (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hx) he
  subst this
  exact hPQ _ hP hQ

lemma Cv_empty {t : T2T} {P : SLoc → Prop} : X.Cv t P ∅ := fun y hy => absurd hy (by simp)

lemma Cv_union {t : T2T} {P : SLoc → Prop} {A B : Finset S} (hA : X.Cv t P A) (hB : X.Cv t P B) :
    X.Cv t P (A ∪ B) := by
  intro y hy
  rcases Finset.mem_union.mp hy with h | h
  exacts [hA y h, hB y h]

lemma Cv_biUnion {t : T2T} {P : SLoc → Prop} {β : Type*} {s : Finset β} {f : β → Finset S}
    (h : ∀ b ∈ s, X.Cv t P (f b)) : X.Cv t P (s.biUnion f) := by
  intro y hy
  obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.mp hy
  exact h b hb y hy

lemma Cv_mono {t : T2T} {P Q : SLoc → Prop} {A B : Finset S} (hA : X.Cv t P A) (hBA : B ⊆ A)
    (hPQ : ∀ x, P x → Q x) : X.Cv t Q B := by
  intro y hy
  obtain ⟨x, hx, hP, he⟩ := hA y (hBA hy)
  exact ⟨x, hx, hPQ x hP, he⟩

lemma inl_mem_TLs {t : T2T} {o : OLoc} (h : o ∈ oLocs t []) : Sum.inl o ∈ TLs X.kind2 t :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

lemma inr_mem_TLs {t : T2T} {r : ORd} (h : r ∈ oRds t []) {ℓ : Loc}
    (hℓ : ℓ ∈ locs (treeOf (X.kA r)) []) : Sum.inr (r, ℓ) ∈ TLs X.kind2 t :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, h, Finset.mem_image_of_mem _ hℓ⟩)

lemma Cv_embO {t : T2T} {P : SLoc → Prop} {A : Finset S}
    (h : ∀ y ∈ A, ∃ o ∈ oLocs t [], P (.inl o) ∧ X.embO o = y) : X.Cv t P A := by
  intro y hy
  obtain ⟨o, ho, hP, rfl⟩ := h y hy
  exact ⟨.inl o, inl_mem_TLs ho, hP, rfl⟩

lemma Cv_image {t : T2T} {P : SLoc → Prop} {L : Finset OLoc}
    (h : ∀ o ∈ L, o ∈ oLocs t [] ∧ P (.inl o)) : X.Cv t P (L.image X.embO) := by
  refine Cv_embO fun y hy => ?_
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨o, (h o ho).1, (h o ho).2, rfl⟩

lemma Cv_R1f {t : T2T} {P : SLoc → Prop} {r : ORd} (hr : r ∈ oRds t [])
    (hP : ∀ ℓ, P (.inr (r, ℓ))) (s : Bool) : X.Cv t P (R1f X.kA X.embA X.adv (r, s)) := by
  intro y hy
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (X.R1f_sub (r, s) hy)
  exact ⟨.inr (r, ℓ), inr_mem_TLs hr hℓ, hP ℓ, rfl⟩

lemma Cv_rdsR {t : T2T} {P : SLoc → Prop} {rs : Finset ORd}
    (h : ∀ r ∈ rs, r ∈ oRds t [] ∧ ∀ ℓ, P (.inr (r, ℓ))) : X.Cv t P (X.rdsR rs) := by
  unfold rdsR
  exact Cv_biUnion fun r hr => Cv_union (Cv_R1f (h r hr).1 (h r hr).2 false)
    (Cv_R1f (h r hr).1 (h r hr).2 true)

/-- `embO` is injective on the tree's outer locations -/
lemma embO_injOn {t : T2T} (hinj : X.InjT t) :
    Set.InjOn X.embO (oLocs t [] : Set OLoc) := by
  intro a ha b hb hab
  have := hinj (Finset.mem_coe.mpr (inl_mem_TLs (X := X) (Finset.mem_coe.mp ha)))
    (Finset.mem_coe.mpr (inl_mem_TLs (X := X) (Finset.mem_coe.mp hb))) hab
  exact Sum.inl_injective this

end OCtx

/-! ## 7. Non-vacuity of `InjT`: the canonical embedding into the tree's own locations -/

/-- the context whose location type is (the tree's symbolic locations) + one junk point -/
noncomputable def canonCtx (kind2 : Bool) (t : T2T) : OCtx (Option ↥(TLs kind2 t)) where
  kind2 := kind2
  embO o := if h : Sum.inl o ∈ TLs kind2 t then some ⟨_, h⟩ else none
  embA r ℓ := if h : Sum.inr (r, ℓ) ∈ TLs kind2 t then some ⟨_, h⟩ else none
  adv _ _ := 0

lemma canon_emb {kind2 : Bool} {t : T2T} {x : SLoc} (h : x ∈ TLs kind2 t) :
    (canonCtx kind2 t).emb x = some ⟨x, h⟩ := by
  rcases x with o | ⟨r, ℓ⟩ <;> simp [OCtx.emb, canonCtx, h]

theorem canonCtx_injT (kind2 : Bool) (t : T2T) : (canonCtx kind2 t).InjT t := by
  intro x hx y hy hxy
  have hx' : x ∈ TLs kind2 t := Finset.mem_coe.mp hx
  have hy' : y ∈ TLs kind2 t := Finset.mem_coe.mp hy
  rw [canon_emb hx', canon_emb hy'] at hxy
  exact congrArg Subtype.val (Option.some.inj hxy)

end FactoryOuter

#print axioms FactoryOuter.mem_oEvs
#print axioms FactoryOuter.oLocs_sub
#print axioms FactoryOuter.OCtx.R1f_sub
#print axioms FactoryOuter.OCtx.R1f_sector
#print axioms FactoryOuter.OCtx.disj_Cv
#print axioms FactoryOuter.canonCtx_injT

end FTQC
