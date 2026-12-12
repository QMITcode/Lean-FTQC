/-
Stage 8: cardinality forms. When every moment function depends only on the cardinality of
its argument (`μ(A) = m(|A|)`, joint `μ(A, A') = m(|A|, |A'|)`), every sum over subsets in the
numbers of the development is a binomial sum. This file gives a computable mirror on `ℚ` of
each recursion and proves that the real-valued definitions (`numsN`, `numsTG`, `wholeMu`,
`multiMu`, `coneW`, `progW`) are the casts of the mirror. Equalities, not inequalities.

Generic in the coordinate type `C` (`Fintype`, `DecidableEq`), with `n = Fintype.card C`.
Nothing earlier is modified.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.Closure
import FTQC.Columns.Columns

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace CardForms

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns

/-! ## 1. The mirror on `ℚ` -/

section Mirror

/-- primed convention on cardinalities: value `1` at `0` -/
def primeQ (m : ℕ → ℚ) (k : ℕ) : ℚ := if k = 0 then 1 else m k

/-- two-argument primed convention: value `1` at `(0, 0)` -/
def prime2Q (m : ℕ → ℕ → ℚ) (j l : ℕ) : ℚ := if j = 0 ∧ l = 0 then 1 else m j l

/-- `μ_Y` (`muYn`) -/
def muYnQ (m : ℕ → ℚ) (q : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (primeQ m j * q ^ (k - j))

/-- `junkN` -/
def junkNQ (n : ℕ) (pA pB : ℚ) (mA mB : ℕ → ℚ) (qm : ℚ) (wmin : ℕ) : ℚ :=
  pA * pB + (n.choose wmin : ℚ) *
    ∑ j ∈ range (wmin + 1), (wmin.choose j : ℚ) * (primeQ mA j * muYnQ mB qm (wmin - j))

/-- `inhN` -/
def inhNQ (pA pB : ℚ) (mA mB : ℕ → ℚ) (qm : ℚ) (k : ℕ) : ℚ :=
  mA k * muYnQ mB qm k + pB * mA k + pA * muYnQ mB qm k

/-- `dirtN` -/
def dirtNQ (pA pB : ℚ) (mA mB : ℕ → ℚ) (qm qg : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (qg ^ (k - j) * primeQ (inhNQ pA pB mA mB qm) j)

/-- `dirtON` -/
def dirtONQ (mA mB : ℕ → ℚ) (qg : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (primeQ mA j * muYnQ mB qg (k - j))

/-- `rhoN` -/
def rhoNQ (n : ℕ) (pA pB : ℚ) (mA mB : ℕ → ℚ) (rs : ℚ) : ℚ :=
  pA + pB + n * mA 1 + n * mB 1 + rs

/-- rational node parameters of an inner tree -/
structure ParamsQ where
  K : ℕ
  wmin : ℕ
  qm : ℚ
  qg : Bool → ℚ
  rhoStep : ℚ

/-- the real parameters -/
def ParamsQ.toR (tp : ParamsQ) : Params := ⟨tp.K, tp.wmin, tp.qm, fun s => (tp.qg s : ℝ), tp.rhoStep⟩

/-- rational inner tree whose leaf moments are cardinality functions -/
inductive NTreeQ where
  | leaf (pi : Bool → ℚ) (mu : Bool → ℕ → ℚ) : NTreeQ
  | node (x : Bool) (tp : ParamsQ) (l r : NTreeQ) : NTreeQ

/-- the real tree on coordinates `C` -/
noncomputable def NTreeQ.toN (C : Type*) : NTreeQ → NTree C
  | .leaf pi mu => .leaf (fun s => (pi s : ℝ)) (fun s A => (mu s A.card : ℝ))
  | .node x tp l r => .node x tp.toR (l.toN C) (r.toN C)

abbrev NQ := (Bool → ℚ) × (Bool → ℕ → ℚ)

def nodeRhoQ (n : ℕ) (tp : ParamsQ) (x : Bool) (a b : NQ) : ℚ :=
  rhoNQ n (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.rhoStep

/-- `nodeNumsF` -/
def nodeNumsQ (n : ℕ) (tp : ParamsQ) (x : Bool) (a b : NQ) : NQ :=
  (fun s => if s = x then
      junkNQ n (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm tp.wmin / (1 - nodeRhoQ n tp x a b)
        + nodeRhoQ n tp x a b ^ tp.K
    else (a.1 s + b.1 s) / (1 - nodeRhoQ n tp x a b) + nodeRhoQ n tp x a b ^ tp.K,
   fun s k => if s = x then
      dirtNQ (a.1 x) (b.1 x) (a.2 x) (b.2 x) tp.qm (tp.qg x) k / (1 - nodeRhoQ n tp x a b)
    else dirtONQ (a.2 s) (b.2 s) (tp.qg s) k / (1 - nodeRhoQ n tp x a b))

/-- `numsN` -/
def numsNQ (n : ℕ) : NTreeQ → NQ
  | .leaf pi mu => (pi, mu)
  | .node x tp l r => nodeNumsQ n tp x (numsNQ n l) (numsNQ n r)

/-! Outer (shared two-sector) trees -/

/-- `wholeMu` -/
def wholeQ (m : ℕ → ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * prime2Q m j (k - j)

/-- `rhoS` -/
def rhoSQ (n : ℕ) (pA pB : ℚ) (mA mB : ℕ → ℕ → ℚ) (rs : ℚ) : ℚ :=
  pA + pB + n * wholeQ mA 1 + n * wholeQ mB 1 + rs

/-- `muYsG` -/
def muYsGQ (mB : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (primeQ (wholeQ mB) j * primeQ g (k - j))

/-- `junkG` -/
def junkGQ (n : ℕ) (pA pB : ℚ) (mA mB : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (wmin : ℕ) : ℚ :=
  pA * pB + (n.choose wmin : ℚ) *
    ∑ j ∈ range (wmin + 1), (wmin.choose j : ℚ) * (wholeQ mA j * primeQ (muYsGQ mB g) (wmin - j))

/-- `zbG` -/
def zbGQ (pB : ℚ) (mB : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (k : ℕ) : ℚ :=
  if k = 0 then 1 else muYsGQ mB g k + pB

/-- `inhG` -/
def inhGQ (pA pB : ℚ) (mA mB : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (mA j (k - j) * zbGQ pB mB g j) + pA * muYsGQ mB g k

/-- `jointG` -/
def jointGQ (pA pB : ℚ) (mA mB : ℕ → ℕ → ℚ) (g gf : ℕ → ℚ) (k l : ℕ) : ℚ :=
  primeQ (inhGQ pA pB mA mB g) k * primeQ gf l

/-- `otherMuG` -/
def otherMuGQ (mA mB : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (k l : ℕ) : ℚ :=
  (∑ j ∈ range (k + 1), (k.choose j : ℚ) * (wholeQ mA j * primeQ (wholeQ mB) (k - j))) *
    primeQ g l

/-- rational node parameters of an outer tree; the rates are `powRate gm`, `powRate (gf s)` -/
structure ParamsGQ where
  K : ℕ
  wmin : ℕ
  gm : ℚ
  gf : Bool → ℚ
  rhoStep : ℚ

def ParamsGQ.toG (C : Type*) (np : ParamsGQ) : ParamsG C :=
  ⟨np.K, np.wmin, powRate (np.gm : ℝ), fun s => powRate (np.gf s : ℝ), np.rhoStep⟩

/-- rational outer tree whose leaf joint moments are cardinality functions -/
inductive TTreeQ where
  | leaf (pi : Bool → ℚ) (mu : Bool → ℕ → ℕ → ℚ) : TTreeQ
  | node (x : Bool) (np : ParamsGQ) (l r : TTreeQ) : TTreeQ

noncomputable def TTreeQ.toG (C : Type*) : TTreeQ → TTreeG C
  | .leaf pi mu => .leaf (fun s => (pi s : ℝ)) (fun s A A' => (mu s A.card A'.card : ℝ))
  | .node x np l r => .node x (np.toG C) (l.toG C) (r.toG C)

abbrev NTQ := (Bool → ℚ) × (Bool → ℕ → ℕ → ℚ)

def rhoTGQ (n : ℕ) (np : ParamsGQ) (x : Bool) (a b : NTQ) : ℚ :=
  rhoSQ n (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.rhoStep

/-- `nodeNumsTG` -/
def nodeNumsTGQ (n : ℕ) (np : ParamsGQ) (x : Bool) (a b : NTQ) : NTQ :=
  (fun s => if s = x then
      junkGQ n (a.1 x) (b.1 x) (a.2 x) (b.2 x) (fun k => np.gm ^ k) np.wmin /
        (1 - rhoTGQ n np x a b) + rhoTGQ n np x a b ^ np.K
    else (a.1 s + b.1 s) / (1 - rhoTGQ n np x a b) + rhoTGQ n np x a b ^ np.K,
   fun s k l => if s = x then
      jointGQ (a.1 x) (b.1 x) (a.2 x) (b.2 x) (fun k => np.gm ^ k) (fun k => np.gf x ^ k) k l /
        (1 - rhoTGQ n np x a b)
    else otherMuGQ (a.2 s) (b.2 s) (fun k => np.gf s ^ k) k l / (1 - rhoTGQ n np x a b))

/-- `numsTG` -/
def numsTGQ (n : ℕ) : TTreeQ → NTQ
  | .leaf pi mu => (pi, mu)
  | .node x np l r => nodeNumsTGQ n np x (numsTGQ n l) (numsTGQ n r)

/-! Unions of processes, cones, outer events -/

/-- `multiMu` -/
def multiQ : List (ℕ → ℚ) → ℕ → ℚ
  | [], k => if k = 0 then 1 else 0
  | m :: l, k => ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (primeQ m j * multiQ l (k - j))

/-- `coneW` with `L` locations of weight `p` per coordinate -/
def coneWQ (n : ℕ) (L : ℕ) (p : ℚ) (pis : List ℚ) (mus : List (ℕ → ℚ)) (t : ℕ) : ℚ :=
  pis.sum + (n.choose (t + 1) : ℚ) * multiQ ((fun k => (L * p) ^ k) :: mus) (t + 1)

/-- `progW` with every column sum equal to `β` -/
def progWQ (n : ℕ) (β : ℚ) (mus : List (ℕ → ℚ)) (t : ℕ) : ℚ :=
  (n.choose (t + 1) : ℚ) * multiQ ((fun k => β ^ k) :: mus) (t + 1)

end Mirror

/-! ## 2. Cardinality functions and the binomial reduction -/

section Proofs

variable {C : Type*} [DecidableEq C] [Fintype C]

/-- `μ(A) = m(|A|)` -/
@[reducible] def IsCard (mu : Finset C → ℝ) (m : ℕ → ℚ) : Prop := ∀ A, mu A = (m A.card : ℝ)

/-- `μ(A, A') = m(|A|, |A'|)` -/
@[reducible] def IsCard2 (mu : Finset C → Finset C → ℝ) (m : ℕ → ℕ → ℚ) : Prop :=
  ∀ A A', mu A A' = (m A.card A'.card : ℝ)

/-- THE REDUCTION: a sum over the splittings of `A` of a function of the two cardinalities is
a binomial sum. -/
lemma bsum (A : Finset C) (F : ℕ → ℕ → ℝ) :
    ∑ A2 ∈ A.powerset, F A2.card (A \ A2).card =
      ∑ j ∈ range (A.card + 1), (A.card.choose j : ℝ) * F j (A.card - j) := by
  have h1 : ∀ A2 ∈ A.powerset, F A2.card (A \ A2).card = (fun j => F j (A.card - j)) A2.card :=
    fun A2 h => by rw [card_sdiff_of_subset (mem_powerset.mp h)]
  rw [Finset.sum_congr rfl h1]
  have := Finset.sum_powerset_apply_card (fun j => F j (A.card - j)) (x := A)
  simp only [nsmul_eq_mul] at this
  exact this

/-- sums over the sets of a fixed size -/
lemma sum_pc (k : ℕ) (f : ℕ → ℝ) :
    ∑ A ∈ powersetCard k (univ : Finset C), f A.card = ((Fintype.card C).choose k : ℝ) * f k := by
  have h1 : ∀ A ∈ powersetCard k (univ : Finset C), f A.card = f k :=
    fun A h => by rw [(mem_powersetCard.mp h).2]
  rw [Finset.sum_congr rfl h1, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

lemma sum_single {mu : Finset C → ℝ} {m : ℕ → ℚ} (h : IsCard mu m) :
    ∑ c, mu {c} = ((Fintype.card C : ℚ) * m 1 : ℚ) := by
  simp only [IsCard, IsCard2] at *
  simp only [h, card_singleton, sum_const, card_univ, nsmul_eq_mul]
  push_cast; ring

lemma isCard_prime {mu : Finset C → ℝ} {m : ℕ → ℚ} (h : IsCard mu m) :
    IsCard (prime mu) (primeQ m) := by
  intro A
  unfold prime primeQ
  by_cases hA : A = ∅
  · subst hA; simp
  · have : A.card ≠ 0 := fun h' => hA (card_eq_zero.mp h')
    rw [if_neg hA, if_neg this, h A]

lemma isCard_pow (q : ℚ) : IsCard (powRate (q : ℝ) : Finset C → ℝ) (fun k => q ^ k) := by
  intro A; simp [powRate]

lemma isCard_prime2 {mu : Finset C → Finset C → ℝ} {m : ℕ → ℕ → ℚ} (h : IsCard2 mu m) :
    IsCard2 (prime2 mu) (prime2Q m) := by
  intro A A'
  unfold prime2 prime2Q
  by_cases hA : A = ∅ ∧ A' = ∅
  · rw [if_pos hA, if_pos ⟨card_eq_zero.mpr hA.1, card_eq_zero.mpr hA.2⟩]; simp
  · have : ¬ (A.card = 0 ∧ A'.card = 0) := fun h' =>
      hA ⟨card_eq_zero.mp h'.1, card_eq_zero.mp h'.2⟩
    rw [if_neg hA, if_neg this, h A A']

/-! ### Inner trees (`numsN`) -/

lemma isCard_muYn {mu : Finset C → ℝ} {m : ℕ → ℚ} (h : IsCard mu m) (q : ℚ) :
    IsCard (muYn mu (q : ℝ)) (muYnQ m q) := by
  intro A
  have hp := isCard_prime h
  unfold muYn muYnQ
  simp only [IsCard, IsCard2] at *
  simp only [hp]
  rw [bsum A (fun j l => ((primeQ m j : ℚ) : ℝ) * ((q : ℚ) : ℝ) ^ l)]
  push_cast; rfl

lemma junkN_eq {muA muB : Finset C → ℝ} {mA mB : ℕ → ℚ} (hA : IsCard muA mA)
    (hB : IsCard muB mB) (pA pB qm : ℚ) (wmin : ℕ) :
    junkN (pA : ℝ) (pB : ℝ) muA muB (qm : ℝ) wmin =
      (junkNQ (Fintype.card C) pA pB mA mB qm wmin : ℝ) := by
  have hp := isCard_prime hA
  have hy := isCard_muYn hB qm
  unfold junkN junkNQ
  simp only [IsCard, IsCard2] at *
  simp only [hp, hy]
  have hi : ∀ A0 : Finset C, ∑ A2 ∈ A0.powerset,
      ((primeQ mA A2.card : ℚ) : ℝ) * ((muYnQ mB qm (A0 \ A2).card : ℚ) : ℝ) =
      ((∑ j ∈ range (A0.card + 1), (A0.card.choose j : ℚ) *
        (primeQ mA j * muYnQ mB qm (A0.card - j)) : ℚ) : ℝ) := by
    intro A0
    rw [bsum A0 (fun j l => ((primeQ mA j : ℚ) : ℝ) * ((muYnQ mB qm l : ℚ) : ℝ))]
    push_cast; rfl
  simp only [hi]
  rw [sum_pc wmin (fun k => ((∑ j ∈ range (k + 1), (k.choose j : ℚ) *
        (primeQ mA j * muYnQ mB qm (k - j)) : ℚ) : ℝ))]
  push_cast; rfl

lemma isCard_inhN {muA muB : Finset C → ℝ} {mA mB : ℕ → ℚ} (hA : IsCard muA mA)
    (hB : IsCard muB mB) (pA pB qm : ℚ) :
    IsCard (inhN (pA : ℝ) (pB : ℝ) muA muB (qm : ℝ)) (inhNQ pA pB mA mB qm) := by
  intro A
  unfold inhN inhNQ
  rw [hA A, isCard_muYn hB qm A]
  push_cast; ring

lemma isCard_dirtN {muA muB : Finset C → ℝ} {mA mB : ℕ → ℚ} (hA : IsCard muA mA)
    (hB : IsCard muB mB) (pA pB qm qg : ℚ) :
    IsCard (dirtN (pA : ℝ) (pB : ℝ) muA muB (qm : ℝ) (qg : ℝ)) (dirtNQ pA pB mA mB qm qg) := by
  intro A
  have hp := isCard_prime (isCard_inhN hA hB pA pB qm)
  unfold dirtN dirtNQ
  simp only [IsCard, IsCard2] at *
  simp only [hp]
  rw [bsum A (fun j l => ((qg : ℚ) : ℝ) ^ l * ((primeQ (inhNQ pA pB mA mB qm) j : ℚ) : ℝ))]
  push_cast; rfl

lemma isCard_dirtON {muA muB : Finset C → ℝ} {mA mB : ℕ → ℚ} (hA : IsCard muA mA)
    (hB : IsCard muB mB) (qg : ℚ) :
    IsCard (dirtON muA muB (qg : ℝ)) (dirtONQ mA mB qg) := by
  intro A
  have hp := isCard_prime hA
  have hy := isCard_muYn hB qg
  unfold dirtON dirtONQ
  simp only [IsCard, IsCard2] at *
  simp only [hp, hy]
  rw [bsum A (fun j l => ((primeQ mA j : ℚ) : ℝ) * ((muYnQ mB qg l : ℚ) : ℝ))]
  push_cast; rfl

lemma rhoN_eq {muA muB : Finset C → ℝ} {mA mB : ℕ → ℚ} (hA : IsCard muA mA)
    (hB : IsCard muB mB) (pA pB rs : ℚ) :
    rhoN (pA : ℝ) (pB : ℝ) muA muB (rs : ℝ) = (rhoNQ (Fintype.card C) pA pB mA mB rs : ℝ) := by
  unfold rhoN rhoNQ
  rw [sum_single hA, sum_single hB]
  push_cast; ring

/-- real numbers `a` represented by rational cardinality numbers `aq` -/
def Rep (a : (Bool → ℝ) × (Bool → Finset C → ℝ)) (aq : NQ) : Prop :=
  (∀ s, a.1 s = (aq.1 s : ℝ)) ∧ ∀ s, IsCard (a.2 s) (aq.2 s)

lemma rep_node {a b : (Bool → ℝ) × (Bool → Finset C → ℝ)} {aq bq : NQ} (ha : Rep a aq)
    (hb : Rep b bq) (tp : ParamsQ) (x : Bool) :
    Rep (nodeNumsF tp.toR x a b) (nodeNumsQ (Fintype.card C) tp x aq bq) := by
  have hr : nodeRho tp.toR x a b = (nodeRhoQ (Fintype.card C) tp x aq bq : ℝ) := by
    unfold nodeRho nodeRhoQ
    rw [ha.1, hb.1]
    exact rhoN_eq (ha.2 x) (hb.2 x) _ _ _
  constructor
  · intro s
    simp only [nodeNumsF, nodeNumsQ, hr]
    split_ifs
    · rw [ha.1, hb.1]
      rw [show tp.toR.qm = ((tp.qm : ℚ) : ℝ) from rfl, show tp.toR.wmin = tp.wmin from rfl,
        show tp.toR.K = tp.K from rfl, junkN_eq (ha.2 x) (hb.2 x)]
      push_cast; rfl
    · rw [ha.1, hb.1, show tp.toR.K = tp.K from rfl]
      push_cast; rfl
  · intro s A
    simp only [nodeNumsF, nodeNumsQ, hr]
    split_ifs
    · rw [ha.1, hb.1]
      rw [show tp.toR.qm = ((tp.qm : ℚ) : ℝ) from rfl,
        show tp.toR.qg x = ((tp.qg x : ℚ) : ℝ) from rfl, isCard_dirtN (ha.2 x) (hb.2 x)]
      push_cast; rfl
    · rw [show tp.toR.qg s = ((tp.qg s : ℚ) : ℝ) from rfl, isCard_dirtON (ha.2 s) (hb.2 s)]
      push_cast; rfl

/-- **Inner trees.** The numbers `numsN` of a tree with cardinality leaves and rational
parameters are the casts of the mirror `numsNQ` (with `n = |C|`). -/
theorem rep_numsN : ∀ t : NTreeQ, Rep (numsN (t.toN C)) (numsNQ (Fintype.card C) t)
  | .leaf _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | .node x tp l r => rep_node (rep_numsN l) (rep_numsN r) tp x

theorem numsN_pi (t : NTreeQ) (s : Bool) :
    (numsN (t.toN C)).1 s = ((numsNQ (Fintype.card C) t).1 s : ℝ) := (rep_numsN t).1 s

theorem numsN_mu (t : NTreeQ) (s : Bool) (A : Finset C) :
    (numsN (t.toN C)).2 s A = ((numsNQ (Fintype.card C) t).2 s A.card : ℝ) :=
  (rep_numsN t).2 s A

/-! ### Outer trees (`numsTG`, `wholeMu`) -/

lemma isCard_whole {mu : Finset C → Finset C → ℝ} {m : ℕ → ℕ → ℚ} (h : IsCard2 mu m) :
    IsCard (wholeMu mu) (wholeQ m) := by
  intro A
  have hp := isCard_prime2 h
  unfold wholeMu wholeQ
  simp only [IsCard, IsCard2] at *
  simp only [hp]
  rw [bsum A (fun j l => ((prime2Q m j l : ℚ) : ℝ))]
  push_cast; rfl

lemma isCard_muYsG {muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ} {mB : ℕ → ℕ → ℚ}
    {gq : ℕ → ℚ} (hB : IsCard2 muB mB) (hg : IsCard g gq) :
    IsCard (muYsG muB g) (muYsGQ mB gq) := by
  intro A
  have h1 := isCard_prime (isCard_whole hB)
  have h2 := isCard_prime hg
  unfold muYsG muYG muYsGQ
  simp only [IsCard, IsCard2] at *
  simp only [h1, h2]
  rw [bsum A (fun j l => ((primeQ (wholeQ mB) j : ℚ) : ℝ) * ((primeQ gq l : ℚ) : ℝ))]
  push_cast; rfl

lemma junkG_eq {muA muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ} {mA mB : ℕ → ℕ → ℚ}
    {gq : ℕ → ℚ} (hA : IsCard2 muA mA) (hB : IsCard2 muB mB) (hg : IsCard g gq)
    (pA pB : ℚ) (wmin : ℕ) :
    junkG (pA : ℝ) (pB : ℝ) muA muB g wmin =
      (junkGQ (Fintype.card C) pA pB mA mB gq wmin : ℝ) := by
  have h1 := isCard_whole hA
  have h2 := isCard_prime (isCard_muYsG hB hg)
  unfold junkG junkGQ
  simp only [IsCard, IsCard2] at *
  simp only [h1, h2]
  have hi : ∀ A0 : Finset C, ∑ A2 ∈ A0.powerset,
      ((wholeQ mA A2.card : ℚ) : ℝ) * ((primeQ (muYsGQ mB gq) (A0 \ A2).card : ℚ) : ℝ) =
      ((∑ j ∈ range (A0.card + 1), (A0.card.choose j : ℚ) *
        (wholeQ mA j * primeQ (muYsGQ mB gq) (A0.card - j)) : ℚ) : ℝ) := by
    intro A0
    rw [bsum A0 (fun j l => ((wholeQ mA j : ℚ) : ℝ) * ((primeQ (muYsGQ mB gq) l : ℚ) : ℝ))]
    push_cast; rfl
  simp only [hi]
  rw [sum_pc wmin (fun k => ((∑ j ∈ range (k + 1), (k.choose j : ℚ) *
        (wholeQ mA j * primeQ (muYsGQ mB gq) (k - j)) : ℚ) : ℝ))]
  push_cast; rfl

lemma isCard_zbG {muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ} {mB : ℕ → ℕ → ℚ}
    {gq : ℕ → ℚ} (hB : IsCard2 muB mB) (hg : IsCard g gq) (pB : ℚ) :
    IsCard (zbG (pB : ℝ) muB g) (zbGQ pB mB gq) := by
  intro A
  unfold zbG zbGQ
  by_cases hA : A = ∅
  · subst hA; simp
  · have : A.card ≠ 0 := fun h' => hA (card_eq_zero.mp h')
    rw [if_neg hA, if_neg this, isCard_muYsG hB hg A]
    push_cast; rfl

lemma isCard_inhG {muA muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ}
    {mA mB : ℕ → ℕ → ℚ} {gq : ℕ → ℚ} (hA : IsCard2 muA mA) (hB : IsCard2 muB mB)
    (hg : IsCard g gq) (pA pB : ℚ) :
    IsCard (inhG (pA : ℝ) (pB : ℝ) muA muB g) (inhGQ pA pB mA mB gq) := by
  intro A
  have hz := isCard_zbG hB hg pB
  unfold inhG inhGQ
  simp only [IsCard, IsCard2] at *
  simp only [hA, hz, isCard_muYsG hB hg A]
  rw [bsum A (fun j l => ((mA j l : ℚ) : ℝ) * ((zbGQ pB mB gq j : ℚ) : ℝ))]
  push_cast; rfl

lemma isCard2_jointG {muA muB : Finset C → Finset C → ℝ} {g gf : Finset C → ℝ}
    {mA mB : ℕ → ℕ → ℚ} {gq gfq : ℕ → ℚ} (hA : IsCard2 muA mA) (hB : IsCard2 muB mB)
    (hg : IsCard g gq) (hgf : IsCard gf gfq) (pA pB : ℚ) :
    IsCard2 (jointG (pA : ℝ) (pB : ℝ) muA muB g gf) (jointGQ pA pB mA mB gq gfq) := by
  intro A A'
  unfold jointG jointGQ
  rw [isCard_prime (isCard_inhG hA hB hg pA pB) A, isCard_prime hgf A']
  push_cast; rfl

lemma isCard2_otherMuG {muA muB : Finset C → Finset C → ℝ} {g : Finset C → ℝ}
    {mA mB : ℕ → ℕ → ℚ} {gq : ℕ → ℚ} (hA : IsCard2 muA mA) (hB : IsCard2 muB mB)
    (hg : IsCard g gq) :
    IsCard2 (otherMuG muA muB g) (otherMuGQ mA mB gq) := by
  intro A A'
  have h1 := isCard_whole hA
  have h2 := isCard_prime (isCard_whole hB)
  unfold otherMuG otherMuGQ
  simp only [IsCard, IsCard2] at *
  simp only [h1, h2]
  rw [bsum A (fun j l => ((wholeQ mA j : ℚ) : ℝ) * ((primeQ (wholeQ mB) l : ℚ) : ℝ)),
    isCard_prime hg A']
  push_cast; rfl

lemma rhoS_eq {muA muB : Finset C → Finset C → ℝ} {mA mB : ℕ → ℕ → ℚ} (hA : IsCard2 muA mA)
    (hB : IsCard2 muB mB) (pA pB rs : ℚ) :
    rhoS (pA : ℝ) (pB : ℝ) muA muB (rs : ℝ) = (rhoSQ (Fintype.card C) pA pB mA mB rs : ℝ) := by
  unfold rhoS rhoSQ
  rw [sum_single (isCard_whole hA), sum_single (isCard_whole hB)]
  push_cast; ring

/-- real two-sector numbers represented by rational cardinality numbers -/
def Rep2 (a : NumT C) (aq : NTQ) : Prop :=
  (∀ s, a.1 s = (aq.1 s : ℝ)) ∧ ∀ s, IsCard2 (a.2 s) (aq.2 s)

lemma rep2_node {a b : NumT C} {aq bq : NTQ} (ha : Rep2 a aq) (hb : Rep2 b bq) (np : ParamsGQ)
    (x : Bool) : Rep2 (nodeNumsTG (np.toG C) x a b) (nodeNumsTGQ (Fintype.card C) np x aq bq) := by
  have hr : rhoTG (np.toG C) x a b = (rhoTGQ (Fintype.card C) np x aq bq : ℝ) := by
    unfold rhoTG rhoTGQ
    rw [ha.1, hb.1]
    exact rhoS_eq (ha.2 x) (hb.2 x) _ _ _
  have hgm : IsCard (np.toG C).gm (fun k => np.gm ^ k) := isCard_pow np.gm
  have hgf : ∀ s, IsCard ((np.toG C).gf s) (fun k => np.gf s ^ k) := fun s => isCard_pow (np.gf s)
  constructor
  · intro s
    simp only [nodeNumsTG, nodeNumsTGQ, hr]
    split_ifs
    · rw [ha.1, hb.1, show (np.toG C).wmin = np.wmin from rfl, show (np.toG C).K = np.K from rfl,
        junkG_eq (ha.2 x) (hb.2 x) hgm]
      push_cast; rfl
    · rw [ha.1, hb.1, show (np.toG C).K = np.K from rfl]
      push_cast; rfl
  · intro s A A'
    simp only [nodeNumsTG, nodeNumsTGQ, hr]
    split_ifs
    · rw [ha.1, hb.1, isCard2_jointG (ha.2 x) (hb.2 x) hgm (hgf x)]
      push_cast; rfl
    · rw [isCard2_otherMuG (ha.2 s) (hb.2 s) (hgf s)]
      push_cast; rfl

/-- **Outer trees.** The numbers `numsTG` of a two-sector tree with cardinality leaves and rates
`powRate` are the casts of the mirror `numsTGQ`. -/
theorem rep_numsTG : ∀ t : TTreeQ, Rep2 (numsTG (t.toG C)) (numsTGQ (Fintype.card C) t)
  | .leaf _ _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | .node x np l r => rep2_node (rep_numsTG l) (rep_numsTG r) np x

theorem numsTG_pi (t : TTreeQ) (s : Bool) :
    (numsTG (t.toG C)).1 s = ((numsTGQ (Fintype.card C) t).1 s : ℝ) := (rep_numsTG t).1 s

theorem wholeMu_numsTG (t : TTreeQ) (s : Bool) (A : Finset C) :
    wholeMu ((numsTG (t.toG C)).2 s) A = (wholeQ ((numsTGQ (Fintype.card C) t).2 s) A.card : ℝ) :=
  isCard_whole ((rep_numsTG t).2 s) A

/-! ### Unions of processes, cones, outer events -/

lemma isCard_multiMu {P : Type*} [DecidableEq P] (mu : P → Finset C → ℝ) (ms : P → ℕ → ℚ) :
    ∀ l : List P, (∀ j ∈ l, IsCard (mu j) (ms j)) → IsCard (multiMu mu l) (multiQ (l.map ms))
  | [], _ => by
    intro A
    simp only [multiMu, List.map_nil, multiQ]
    by_cases hA : A = ∅
    · subst hA; simp
    · have : A.card ≠ 0 := fun h' => hA (card_eq_zero.mp h')
      rw [if_neg hA, if_neg this]; simp
  | j :: l, h => by
    intro A
    have hj := isCard_prime (h j List.mem_cons_self)
    have hl := isCard_multiMu mu ms l (fun i hi => h i (List.mem_cons_of_mem j hi))
    simp only [multiMu, List.map_cons, multiQ, hj, hl]
    rw [bsum A (fun a b => ((primeQ (ms j) a : ℚ) : ℝ) * ((multiQ (l.map ms) b : ℚ) : ℝ))]
    push_cast; rfl

lemma isCard_locMu {w : S → ℝ} {Loc : C → Finset S} {L : ℕ} {p : ℚ} (hw : ∀ s, w s = (p : ℝ))
    (hL : ∀ c, (Loc c).card = L) : IsCard (locMu w Loc) (fun k => ((L : ℚ) * p) ^ k) := by
  intro A
  unfold locMu
  simp only [hw, sum_const, hL, nsmul_eq_mul, prod_const]
  push_cast; rfl

/-- **Cones.** `coneW` with `L` locations of weight `p` at every coordinate and consumed
ancillas with cardinality moments. -/
theorem coneW_eq {Q : Type*} [DecidableEq Q] {w : S → ℝ} {Loc : C → Finset S} {L : ℕ} {p : ℚ}
    (hw : ∀ s, w s = (p : ℝ)) (hL : ∀ c, (Loc c).card = L) {anc : List Q} (hnd : anc.Nodup)
    {pi : Q → ℝ} {mu : Q → Finset C → ℝ} (pis : Q → ℚ) (mus : Q → ℕ → ℚ)
    (hpi : ∀ a ∈ anc, pi a = (pis a : ℝ)) (hmu : ∀ a ∈ anc, IsCard (mu a) (mus a)) (t : ℕ) :
    coneW w Loc anc pi mu t = (coneWQ (Fintype.card C) L p (anc.map pis) (anc.map mus) t : ℝ) := by
  unfold coneW coneTail coneWQ
  rw [List.sum_toFinset _ hnd]
  have hm : IsCard (multiMu (oMu w Loc mu) (procs anc))
      (multiQ ((procs anc).map (fun j => j.elim (fun k => ((L : ℚ) * p) ^ k) mus))) := by
    refine isCard_multiMu _ _ _ fun j hj => ?_
    rcases j with _ | a
    · exact isCard_locMu hw hL
    · exact hmu a (mem_procs_some.mp hj)
  simp only [IsCard, IsCard2] at *
  simp only [hm]
  rw [sum_pc (t + 1) (fun k => ((multiQ ((procs anc).map
    (fun j => j.elim (fun k => ((L : ℚ) * p) ^ k) mus)) k : ℚ) : ℝ))]
  have e1 : (anc.map pi).sum = (((anc.map pis).sum : ℚ) : ℝ) := by
    rw [Rat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left hpi)
  have e2 : (procs anc).map (fun j => j.elim (fun k => ((L : ℚ) * p) ^ k) mus) =
      (fun k => ((L : ℚ) * p) ^ k) :: anc.map mus := by
    simp only [procs, List.map_cons, List.map_map]
    rfl
  rw [e1, e2]
  push_cast; rfl

lemma isCard_colMu {ι : Type*} {v : ι → ℝ} {inner : C → Finset ι} {β : ℚ}
    (h : ∀ c, ∑ e ∈ inner c, v e = (β : ℝ)) : IsCard (colMu v inner) (fun k => β ^ k) := by
  intro A
  unfold colMu
  simp only [IsCard, IsCard2] at *
  simp only [h, prod_const]
  push_cast; rfl

/-- **Outer events.** `progW` with every column sum equal to `β` and consumed outer ancillas
with cardinality moments. -/
theorem progW_eq {ι Q : Type*} [DecidableEq Q] {v : ι → ℝ} {inner : C → Finset ι} {β : ℚ}
    (hβ : ∀ c, ∑ e ∈ inner c, v e = (β : ℝ)) {anc : List Q} {mu : Q → Finset C → ℝ}
    (mus : Q → ℕ → ℚ) (hmu : ∀ a ∈ anc, IsCard (mu a) (mus a)) (t : ℕ) :
    progW v inner anc mu t = (progWQ (Fintype.card C) β (anc.map mus) t : ℝ) := by
  unfold progW progWQ
  have hm : IsCard (multiMu (pMu (colMu v inner) mu) (procs anc))
      (multiQ ((procs anc).map (fun j => j.elim (fun k => β ^ k) mus))) := by
    refine isCard_multiMu _ _ _ fun j hj => ?_
    rcases j with _ | a
    · exact isCard_colMu hβ
    · exact hmu a (mem_procs_some.mp hj)
  simp only [IsCard, IsCard2] at *
  simp only [hm]
  rw [sum_pc (t + 1) (fun k => ((multiQ ((procs anc).map
    (fun j => j.elim (fun k => β ^ k) mus)) k : ℚ) : ℝ))]
  have e2 : (procs anc).map (fun j => j.elim (fun k => β ^ k) mus) =
      (fun k => β ^ k) :: anc.map mus := by
    simp only [procs, List.map_cons, List.map_map]
    rfl
  rw [e2]
  push_cast; rfl

/-! ### The order of the processes does not matter -/

lemma multiMu_swap {P : Type*} [DecidableEq P] (mu : P → Finset C → ℝ) (a b : P) (l : List P)
    (A : Finset C) : multiMu mu (a :: b :: l) A = multiMu mu (b :: a :: l) A := by
  simp only [multiMu, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := A.powerset) (s' := fun A'' => (A \ A'').powerset)]
  · refine Finset.sum_congr rfl fun A'' _ => Finset.sum_congr rfl fun A' _ => ?_
    rw [sdiff_sdiff_comm]; ring
  · intro A' A''
    simp only [mem_powerset, subset_sdiff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3.symm⟩

lemma multiMu_perm {P : Type*} [DecidableEq P] (mu : P → Finset C → ℝ) {l l' : List P}
    (h : l.Perm l') : multiMu mu l = multiMu mu l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => funext A; simp only [multiMu, ih]
  | swap x y l => funext A; exact multiMu_swap mu y x l A
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Proofs

/-- The mirror of the union moment does not depend on the order of the processes. -/
theorem multiQ_perm {L L' : List (ℕ → ℚ)} (h : L.Perm L') (k : ℕ) : multiQ L k = multiQ L' k := by
  classical
  have e : ∀ M : List (ℕ → ℚ), IsCard (multiMu (fun (m : ℕ → ℚ) (B : Finset (Fin k)) =>
      ((m B.card : ℚ) : ℝ)) M) (multiQ (M.map id)) :=
    fun M => isCard_multiMu _ _ M fun _ _ _ => rfl
  have h1 := e L univ
  have h2 := e L' univ
  rw [multiMu_perm _ h, h2, List.map_id, List.map_id, card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1.symm

theorem coneWQ_perm (n L : ℕ) (p : ℚ) {pis pis' : List ℚ} {mus mus' : List (ℕ → ℚ)}
    (h1 : pis.Perm pis') (h2 : mus.Perm mus') (t : ℕ) :
    coneWQ n L p pis mus t = coneWQ n L p pis' mus' t := by
  unfold coneWQ
  rw [h1.sum_eq, multiQ_perm (h2.cons _)]

theorem progWQ_perm (n : ℕ) (β : ℚ) {mus mus' : List (ℕ → ℚ)} (h : mus.Perm mus') (t : ℕ) :
    progWQ n β mus t = progWQ n β mus' t := by
  unfold progWQ
  rw [multiQ_perm (h.cons _)]

end CardForms

#print axioms CardForms.rep_numsN
#print axioms CardForms.rep_numsTG
#print axioms CardForms.coneW_eq
#print axioms CardForms.progW_eq
#print axioms CardForms.multiQ_perm

end FTQC
