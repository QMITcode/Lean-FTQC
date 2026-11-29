/-
Stage 5, T4: the two-level closure theorem in cover form, finite `K`.

Part 1 (generic): the union of finitely many dirt processes on pairwise disjoint regions
(`multiMu`, `multiFam`), the tail over coordinates of such a union (Corollary cor:tail with
moment contracts), the location process of a cone (one set of locations per coordinate),
and a CONE: a decoding event whose coordinate `c` is dirty when a location of `Loc c` is
faulty or a consumed ancilla is dirty at `c`.

Part 2 (two levels): physical sources `S`; inner coordinates `I`; level-1 sources `ι` = inner
decoding events (of the program and of the outer trees); outer columns `Cc`. Inner ancillas
are delivered blocks with (stage-3 style) contracts on physical sources; outer ancillas are
delivered blocks whose events are events on LEVEL-1 PATTERNS (sets of bad inner events) with
contracts by covers by sets of level-1 events. The bound is pushed down to physical sources
by the joint substitution lemma (`subst_joint`), with the level-1 joint covers obtained from
disjoint cones (`allE_cover`).

Part 3: the inner and outer ancilla contracts supplied by the tree theorems of stage 5
(`tree_contract_node_addr`, `tree_contract_two_addr`).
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

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Closure

open CoverAlgebra FilterCalculus Stage3 Substitution Shared

/-! ## Part 1. Unions of processes, tails, cones -/

section Multi

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C] {P : Type*} [DecidableEq P]

/-- region of a list of processes -/
def regL (R : P → Finset S) (l : List P) : Finset S := l.toFinset.biUnion R

lemma regL_cons (R : P → Finset S) (j : P) (l : List P) :
    regL R (j :: l) = R j ∪ regL R l := by
  simp only [regL, List.toFinset_cons, Finset.biUnion_insert]

/-- moment of the union of the processes of `l` (primed convention for each process):
`multiMu [] A = [A = ∅]`, `multiMu (j :: l) A = ∑_{A' ⊆ A} μ_j'(A') multiMu l (A \ A')`. -/
def multiMu (mu : P → Finset C → ℝ) : List P → Finset C → ℝ
  | [], A => if A = ∅ then 1 else 0
  | j :: l, A => ∑ A' ∈ A.powerset, prime (mu j) A' * multiMu mu l (A \ A')

/-- covering family of the union -/
def multiFam (E : P → Finset C → Finset (Finset S)) : List P → Finset C → Finset (Finset S)
  | [], A => if A = ∅ then {∅} else ∅
  | j :: l, A => splitFam (primeFam (E j)) (multiFam E l) A

lemma multiMu_nonneg {mu : P → Finset C → ℝ} (h : ∀ j A, 0 ≤ mu j A) :
    ∀ (l : List P) (A : Finset C), 0 ≤ multiMu mu l A := by
  intro l
  induction l with
  | nil => intro A; simp only [multiMu]; split_ifs <;> norm_num
  | cons j l ih =>
    intro A
    simp only [multiMu]
    exact Finset.sum_nonneg fun A' _ => mul_nonneg (prime_nonneg (h j) _) (ih _)

theorem multi_subset {E : P → Finset C → Finset (Finset S)} {R : P → Finset S} :
    ∀ (l : List P), (∀ j ∈ l, ∀ A, A.Nonempty → ∀ G ∈ E j A, G ⊆ R j) →
      ∀ A, ∀ G ∈ multiFam E l A, G ⊆ regL R l := by
  intro l
  induction l with
  | nil =>
    intro _ A G hG
    simp only [multiFam] at hG
    split_ifs at hG
    · rw [Finset.mem_singleton.mp hG]; exact Finset.empty_subset _
    · simp at hG
  | cons j l ih =>
    intro hs A
    have ih' := ih (fun j' hj' => hs j' (List.mem_cons.mpr (Or.inr hj')))
    have hj0 : j ∈ j :: l := List.mem_cons.mpr (Or.inl rfl)
    rw [regL_cons]
    show ∀ G ∈ splitFam (primeFam (E j)) (multiFam E l) A, G ⊆ R j ∪ regL R l
    exact splitFam_subset
      (fun A' _ G hG => (prime_subset (T := fun _ => R j) (hs j hj0) A' G hG).trans
        Finset.subset_union_left)
      (fun A' _ G hG => (ih' _ G hG).trans Finset.subset_union_right)

theorem multi_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {E : P → Finset C → Finset (Finset S)}
    {R : P → Finset S} {mu : P → Finset C → ℝ} :
    ∀ (l : List P), l.Nodup → (∀ j ∈ l, ∀ A, A.Nonempty → ∀ G ∈ E j A, G ⊆ R j) →
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (R i) (R j)) →
      (∀ j ∈ l, ∀ A, A.Nonempty → weight w (E j A) ≤ mu j A) →
      ∀ A, weight w (multiFam E l A) ≤ multiMu mu l A := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ A
    by_cases hA : A = ∅
    · simp only [multiFam, multiMu, hA, if_true]; exact (weight_singleton_empty w).le
    · simp only [multiFam, multiMu, hA, if_false]; simp [weight]
  | cons j l ih =>
    intro hnd hs hR hwt A
    have hj0 : j ∈ j :: l := List.mem_cons.mpr (Or.inl rfl)
    have up : ∀ {j'}, j' ∈ l → j' ∈ j :: l := fun h => List.mem_cons.mpr (Or.inr h)
    obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
    have hdis : Disjoint (R j) (regL R l) := by
      unfold regL
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hi' := List.mem_toFinset.mp hi
      exact hR j hj0 i (up hi') (fun h => hjl (by rw [h]; exact hi'))
    have ih' := ih hnd' (fun j' hj' => hs j' (up hj'))
      (fun i hi j' hj' h => hR i (up hi) j' (up hj') h) (fun j' hj' => hwt j' (up hj'))
    show weight w (splitFam (primeFam (E j)) (multiFam E l) A) ≤
      ∑ A' ∈ A.powerset, prime (mu j) A' * multiMu mu l (A \ A')
    exact splitFam_weight_le hw (T1 := fun _ => R j) (T2 := fun _ => regL R l)
      (prime_subset (T := fun _ => R j) (hs j hj0))
      (multi_subset l (fun j' hj' => hs j' (up hj'))) (fun _ _ => hdis)
      (prime_weight (hwt j hj0)) ih'

variable [Fintype S]

/-- "no process of `l` is junk, and every `c ∈ A` is dirty in some process of `l`" -/
def multiEv (J : P → Finset (Finset S)) (D : P → C → Finset (Finset S)) (l : List P)
    (A : Finset C) : Finset (Finset S) :=
  univ.filter (fun F => (∀ j ∈ l, F ∉ J j) ∧ ∀ c ∈ A, ∃ j ∈ l, F ∈ D j c)

lemma mem_multiEv {J : P → Finset (Finset S)} {D : P → C → Finset (Finset S)} {l : List P}
    {A : Finset C} {F : Finset S} :
    F ∈ multiEv J D l A ↔ (∀ j ∈ l, F ∉ J j) ∧ ∀ c ∈ A, ∃ j ∈ l, F ∈ D j c := by
  unfold multiEv; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem multi_covered {J : P → Finset (Finset S)} {D : P → C → Finset (Finset S)}
    {E : P → Finset C → Finset (Finset S)} :
    ∀ (l : List P), (∀ j ∈ l, ∀ A, A.Nonempty → Covered (momEv (J j) (D j) A) (E j A)) →
      ∀ A, Covered (multiEv J D l A) (multiFam E l A) := by
  intro l
  induction l with
  | nil =>
    intro _ A F hF
    obtain ⟨-, h⟩ := mem_multiEv.mp hF
    by_cases hA : A = ∅
    · refine ⟨∅, ?_, Finset.empty_subset _⟩
      simp only [multiFam, hA, if_true, Finset.mem_singleton]
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      obtain ⟨j, hj, -⟩ := h c hc
      simp at hj
  | cons j l ih =>
    intro hc A
    have ih' := ih (fun j' hj' => hc j' (List.mem_cons.mpr (Or.inr hj')))
    have hj0 : j ∈ j :: l := List.mem_cons.mpr (Or.inl rfl)
    show Covered _ (splitFam (primeFam (E j)) (multiFam E l) A)
    refine splitFam_covered (X1 := momEv (J j) (D j)) (X2 := multiEv J D l) ?_
      (prime_covered (hc j hj0)) ih'
    intro F hF
    obtain ⟨hJ, hD⟩ := mem_multiEv.mp hF
    have h' : ∀ c ∈ A, F ∈ D j c ∨ ∃ j' ∈ l, F ∈ D j' c := fun c hc' => by
      obtain ⟨j', hj', h⟩ := hD c hc'
      rcases List.mem_cons.mp hj' with h'' | h''
      · rw [h''] at h; exact Or.inl h
      · exact Or.inr ⟨j', h'', h⟩
    obtain ⟨A', hA', h1, h2⟩ := exists_split h'
    exact ⟨A', hA', mem_momEv.mpr ⟨hJ j hj0, h1⟩,
      mem_multiEv.mpr ⟨fun j' hj' => hJ j' (List.mem_cons.mpr (Or.inr hj')), h2⟩⟩

variable [Fintype C]

/-- "no process junk, and more than `t` coordinates dirty in some process" -/
def tailMulti (J : P → Finset (Finset S)) (D : P → C → Finset (Finset S)) (l : List P)
    (t : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => (∀ j ∈ l, F ∉ J j) ∧
    t < (univ.filter (fun c => ∃ j ∈ l, F ∈ D j c)).card)

/-- Tail over coordinates of a union of processes on pairwise disjoint regions
(Corollary cor:tail, cover form with moment contracts). -/
theorem tail_multi {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {J : P → Finset (Finset S)}
    {D : P → C → Finset (Finset S)} {E : P → Finset C → Finset (Finset S)}
    {R : P → Finset S} {mu : P → Finset C → ℝ} (l : List P) (hnd : l.Nodup)
    (hc : ∀ j ∈ l, ∀ A, A.Nonempty → Covered (momEv (J j) (D j) A) (E j A))
    (hs : ∀ j ∈ l, ∀ A, A.Nonempty → ∀ G ∈ E j A, G ⊆ R j)
    (hR : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (R i) (R j))
    (hwt : ∀ j ∈ l, ∀ A, A.Nonempty → weight w (E j A) ≤ mu j A) (t : ℕ) :
    Covered (tailMulti J D l t) ((powersetCard (t + 1) (univ : Finset C)).biUnion (multiFam E l)) ∧
    (∀ G ∈ (powersetCard (t + 1) (univ : Finset C)).biUnion (multiFam E l), G ⊆ regL R l) ∧
    weight w ((powersetCard (t + 1) (univ : Finset C)).biUnion (multiFam E l)) ≤
      ∑ A ∈ powersetCard (t + 1) (univ : Finset C), multiMu mu l A := by
  refine ⟨covered_biUnion (Ev := multiEv J D l) (fun F hF => ?_)
    (fun A _ => multi_covered l hc A), fun G hG => ?_, ?_⟩
  · obtain ⟨-, hJ, hcard⟩ := Finset.mem_filter.mp hF
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
      mem_multiEv.mpr ⟨hJ, fun c hc => (Finset.mem_filter.mp (hA hc)).2⟩⟩
  · obtain ⟨A, -, hG'⟩ := Finset.mem_biUnion.mp hG
    exact multi_subset l hs A G hG'
  · exact (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun A _ => multi_weight hw l hnd hs hR hwt A)

end Multi

section Cone

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]
  {Q : Type*} [DecidableEq Q]

/-- the location process: `c` dirty when a location of `Loc c` is faulty -/
def locD (Loc : C → Finset S) (c : C) : Finset (Finset S) :=
  univ.filter (fun F => ∃ s ∈ Loc c, s ∈ F)

/-- its moment `∏_{c ∈ A} ∑_{s ∈ Loc c} w_s` -/
def locMu (w : S → ℝ) (Loc : C → Finset S) (A : Finset C) : ℝ := ∏ c ∈ A, ∑ s ∈ Loc c, w s

lemma locMu_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (Loc : C → Finset S) (A : Finset C) :
    0 ≤ locMu w Loc A :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun s _ => hw s

/-- The location process has a contract (no junk), when the location sets of different
coordinates are disjoint. -/
theorem loc_contract {w : S → ℝ} {Loc : C → Finset S}
    (hL : ∀ c c', c ≠ c' → Disjoint (Loc c) (Loc c')) :
    Contract w (univ.biUnion Loc) ∅ (locD Loc) 0 (locMu w Loc) := by
  refine ⟨⟨∅, fun F hF => by simp at hF, fun G hG => by simp at hG, by simp [weight]⟩,
    fun A _ => ?_⟩
  have hc : ∀ c, Covered (locD Loc c) ((Loc c).image (fun s => ({s} : Finset S))) := by
    intro c F hF
    obtain ⟨s, hs, hsF⟩ := (Finset.mem_filter.mp hF).2
    exact ⟨{s}, Finset.mem_image_of_mem _ hs, Finset.singleton_subset_iff.mpr hsF⟩
  have hsub : ∀ c, ∀ G ∈ (Loc c).image (fun s => ({s} : Finset S)), G ⊆ Loc c := by
    intro c G hG
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hG
    exact Finset.singleton_subset_iff.mpr hs
  obtain ⟨GH, cGH, sGH, wGH⟩ := allE_cover (w := w) (e := locD Loc) _ Loc hL hc hsub A
  refine ⟨GH, fun F hF => cGH F (mem_allE.mpr fun c hc => (mem_momEv.mp hF).2 c hc),
    fun G hG => (sGH G hG).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)), ?_⟩
  rw [wGH]
  apply le_of_eq
  unfold locMu
  refine Finset.prod_congr rfl fun c _ => ?_
  unfold weight
  rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
  simp [wpow]

/-! The processes of a cone: `none` = its locations, `some a` = a consumed ancilla. -/

def oR (Loc : C → Finset S) (R : Q → Finset S) (j : Option Q) : Finset S :=
  j.elim (univ.biUnion Loc) R
def oJ (J : Q → Finset (Finset S)) (j : Option Q) : Finset (Finset S) := j.elim ∅ J
def oD (Loc : C → Finset S) (D : Q → C → Finset (Finset S)) (j : Option Q) :
    C → Finset (Finset S) := j.elim (locD Loc) D
def oPi (pi : Q → ℝ) (j : Option Q) : ℝ := j.elim 0 pi
def oMu (w : S → ℝ) (Loc : C → Finset S) (mu : Q → Finset C → ℝ) (j : Option Q) :
    Finset C → ℝ := j.elim (locMu w Loc) mu
def procs (anc : List Q) : List (Option Q) := none :: anc.map some

lemma mem_procs_some {anc : List Q} {a : Q} : some a ∈ procs anc ↔ a ∈ anc := by
  simp [procs]

/-- the dirty coordinates of a cone: a location of `Loc c` faulty, or a consumed ancilla dirty
at `c` -/
def dirtSet (Loc : C → Finset S) (anc : List Q) (D : Q → C → Finset (Finset S))
    (F : Finset S) : Finset C :=
  univ.filter (fun c => (∃ s ∈ Loc c, s ∈ F) ∨ ∃ a ∈ anc, F ∈ D a c)

/-- the bad event of a cone with radius `t`: a consumed ancilla is junk, or more than `t`
coordinates are dirty -/
def coneBad (J : Q → Finset (Finset S)) (D : Q → C → Finset (Finset S)) (Loc : C → Finset S)
    (anc : List Q) (t : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => (∃ a ∈ anc, F ∈ J a) ∨ t < (dirtSet Loc anc D F).card)

/-- no consumed ancilla junk, and more than `t` coordinates dirty -/
def coneTailEv (J : Q → Finset (Finset S)) (D : Q → C → Finset (Finset S)) (Loc : C → Finset S)
    (anc : List Q) (t : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => (∀ a ∈ anc, F ∉ J a) ∧ t < (dirtSet Loc anc D F).card)

/-- tail weight of a cone: `∑_{|A| = t+1} μ_∪(A)`, `μ_∪` the moment of the union of the
location process and the consumed ancillas' dirt -/
def coneTail (w : S → ℝ) (Loc : C → Finset S) (anc : List Q) (mu : Q → Finset C → ℝ)
    (t : ℕ) : ℝ :=
  ∑ A ∈ powersetCard (t + 1) (univ : Finset C), multiMu (oMu w Loc mu) (procs anc) A

/-- weight of the bad event of a cone: junk weights of the consumed ancillas plus the tail -/
def coneW (w : S → ℝ) (Loc : C → Finset S) (anc : List Q) (pi : Q → ℝ)
    (mu : Q → Finset C → ℝ) (t : ℕ) : ℝ :=
  ∑ a ∈ anc.toFinset, pi a + coneTail w Loc anc mu t

lemma mem_coneBad {J : Q → Finset (Finset S)} {D : Q → C → Finset (Finset S)}
    {Loc : C → Finset S} {anc : List Q} {t : ℕ} {F : Finset S} :
    F ∈ coneBad J D Loc anc t ↔ (∃ a ∈ anc, F ∈ J a) ∨ t < (dirtSet Loc anc D F).card := by
  unfold coneBad; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_coneTailEv {J : Q → Finset (Finset S)} {D : Q → C → Finset (Finset S)}
    {Loc : C → Finset S} {anc : List Q} {t : ℕ} {F : Finset S} :
    F ∈ coneTailEv J D Loc anc t ↔ (∀ a ∈ anc, F ∉ J a) ∧ t < (dirtSet Loc anc D F).card := by
  unfold coneTailEv; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma coneTail_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (Loc : C → Finset S) (anc : List Q)
    {mu : Q → Finset C → ℝ} (hmu : ∀ a A, 0 ≤ mu a A) (t : ℕ) :
    0 ≤ coneTail w Loc anc mu t := by
  refine Finset.sum_nonneg fun A _ => multiMu_nonneg (fun j A => ?_) _ _
  cases j with
  | none => exact locMu_nonneg hw Loc A
  | some a => exact hmu a A

lemma coneW_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (Loc : C → Finset S) (anc : List Q)
    {pi : Q → ℝ} {mu : Q → Finset C → ℝ} (hpi : ∀ a, 0 ≤ pi a) (hmu : ∀ a A, 0 ≤ mu a A)
    (t : ℕ) : 0 ≤ coneW w Loc anc pi mu t :=
  add_nonneg (Finset.sum_nonneg fun a _ => hpi a) (coneTail_nonneg hw Loc anc hmu t)

/-- The tail of a cone (Corollary cor:tail, cover form): if the location sets of different
coordinates are disjoint, the consumed ancillas have contracts on pairwise disjoint regions
disjoint from the locations, then "no consumed ancilla junk and more than `t` dirty
coordinates" is covered inside the cone's sources with weight `≤ coneTail`. -/
theorem cone_tail {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {Loc : C → Finset S} {R : Q → Finset S}
    {J : Q → Finset (Finset S)} {D : Q → C → Finset (Finset S)} {pi : Q → ℝ}
    {mu : Q → Finset C → ℝ} {anc : List Q} (hnd : anc.Nodup)
    (hL : ∀ c c', c ≠ c' → Disjoint (Loc c) (Loc c'))
    (hLR : ∀ a ∈ anc, ∀ c, Disjoint (Loc c) (R a))
    (hRR : ∀ a ∈ anc, ∀ b ∈ anc, a ≠ b → Disjoint (R a) (R b))
    (hA : ∀ a ∈ anc, Contract w (R a) (J a) (D a) (pi a) (mu a)) (t : ℕ) :
    ∃ GG : Finset (Finset S), Covered (coneTailEv J D Loc anc t) GG ∧
      (∀ G ∈ GG, G ⊆ univ.biUnion Loc ∪ anc.toFinset.biUnion R) ∧
      weight w GG ≤ coneTail w Loc anc mu t := by
  classical
  have hcon : ∀ j ∈ procs anc,
      Contract w (oR Loc R j) (oJ J j) (oD Loc D j) (oPi pi j) (oMu w Loc mu j) := by
    intro j hj
    cases j with
    | none => exact loc_contract hL
    | some a => exact hA a (mem_procs_some.mp hj)
  have hE : ∀ j ∈ procs anc, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv (oJ J j) (oD Loc D j) A) E ∧ (∀ G ∈ E, G ⊆ oR Loc R j) ∧
      weight w E ≤ oMu w Loc mu j A := fun j hj A hA' => (hcon j hj).2 A hA'
  choose! E hEc hEs hEw using hE
  have hnd' : (procs anc).Nodup := by
    unfold procs
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact List.Nodup.map (fun a b h => Option.some.inj h) hnd
  have hR' : ∀ i ∈ procs anc, ∀ j ∈ procs anc, i ≠ j → Disjoint (oR Loc R i) (oR Loc R j) := by
    intro i hi j hj hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some b =>
        show Disjoint (univ.biUnion Loc) (R b)
        rw [Finset.disjoint_biUnion_left]
        exact fun c _ => hLR b (mem_procs_some.mp hj) c
    | some a =>
      cases j with
      | none =>
        show Disjoint (R a) (univ.biUnion Loc)
        rw [Finset.disjoint_biUnion_right]
        exact fun c _ => (hLR a (mem_procs_some.mp hi) c).symm
      | some b =>
        exact hRR a (mem_procs_some.mp hi) b (mem_procs_some.mp hj)
          (fun h => hij (by rw [h]))
  obtain ⟨cov, sub, wt⟩ := tail_multi hw (procs anc) hnd' hEc hEs hR' hEw t
  refine ⟨_, fun F hF => cov F ?_, fun G hG x hx => ?_, wt⟩
  · obtain ⟨hJ, hcard⟩ := mem_coneTailEv.mp hF
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_, lt_of_lt_of_le hcard
      (Finset.card_le_card fun c hc => ?_)⟩
    · cases j with
      | none => simp [oJ]
      | some a => exact hJ a (mem_procs_some.mp hj)
    · obtain ⟨-, h⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h with ⟨s, hs, hsF⟩ | ⟨a, ha, haF⟩
      · exact ⟨none, List.mem_cons.mpr (Or.inl rfl),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hsF⟩⟩
      · exact ⟨some a, mem_procs_some.mpr ha, haF⟩
  · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (sub G hG hx)
    cases j with
    | none => exact Finset.mem_union_left _ hxj
    | some a =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, List.mem_toFinset.mpr (mem_procs_some.mp (List.mem_toFinset.mp hj)), hxj⟩)

/-- The bad event of a cone is covered inside its sources with weight `≤ coneW`. -/
theorem cone_bad {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {Loc : C → Finset S} {R : Q → Finset S}
    {J : Q → Finset (Finset S)} {D : Q → C → Finset (Finset S)} {pi : Q → ℝ}
    {mu : Q → Finset C → ℝ} {anc : List Q} (hnd : anc.Nodup)
    (hL : ∀ c c', c ≠ c' → Disjoint (Loc c) (Loc c'))
    (hLR : ∀ a ∈ anc, ∀ c, Disjoint (Loc c) (R a))
    (hRR : ∀ a ∈ anc, ∀ b ∈ anc, a ≠ b → Disjoint (R a) (R b))
    (hA : ∀ a ∈ anc, Contract w (R a) (J a) (D a) (pi a) (mu a)) (t : ℕ) :
    ∃ GG : Finset (Finset S), Covered (coneBad J D Loc anc t) GG ∧
      (∀ G ∈ GG, G ⊆ univ.biUnion Loc ∪ anc.toFinset.biUnion R) ∧
      weight w GG ≤ coneW w Loc anc pi mu t := by
  classical
  obtain ⟨TF, cTF, sTF, wTF⟩ := cone_tail hw hnd hL hLR hRR hA t
  have hJ : ∀ a ∈ anc, ∃ E : Finset (Finset S), Covered (J a) E ∧ (∀ G ∈ E, G ⊆ R a) ∧
      weight w E ≤ pi a := fun a ha => (hA a ha).1
  choose! EJ cEJ sEJ wEJ using hJ
  refine ⟨anc.toFinset.biUnion EJ ∪ TF, fun F hF => ?_, fun G hG => ?_, ?_⟩
  · by_cases hj : ∃ a ∈ anc, F ∈ J a
    · obtain ⟨a, ha, hFa⟩ := hj
      obtain ⟨G, hG, hGF⟩ := cEJ a ha F hFa
      exact ⟨G, Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨a, List.mem_toFinset.mpr ha, hG⟩), hGF⟩
    · have hcard : t < (dirtSet Loc anc D F).card := by
        rcases mem_coneBad.mp hF with h | h
        · exact absurd h hj
        · exact h
      obtain ⟨G, hG, hGF⟩ := cTF F (mem_coneTailEv.mpr ⟨fun a ha h => hj ⟨a, ha, h⟩, hcard⟩)
      exact ⟨G, Finset.mem_union_right _ hG, hGF⟩
  · rcases Finset.mem_union.mp hG with h | h
    · obtain ⟨a, ha, hGa⟩ := Finset.mem_biUnion.mp h
      exact (sEJ a (List.mem_toFinset.mp ha) G hGa).trans
        ((Finset.subset_biUnion_of_mem R ha).trans Finset.subset_union_right)
    · exact sTF G h
  · unfold coneW
    refine (L2_weight_union hw _ _).trans (add_le_add ?_ wTF)
    exact (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun a ha => wEJ a (List.mem_toFinset.mp ha))

end Cone

/-! ## Part 2. Two levels -/

/-- The data of a two-level program (one Pauli sector; see REPORT5). -/
structure TwoLevel (S I Cc ι Q1 Q2 Ω : Type*) where
  /-- inner ancillas: region, junk, dirt, contract numbers (physical sources) -/
  R1 : Q1 → Finset S
  J1 : Q1 → Finset (Finset S)
  D1 : Q1 → I → Finset (Finset S)
  pi1 : Q1 → ℝ
  mu1 : Q1 → Finset I → ℝ
  /-- inner decoding events `e : ι`: locations of coordinate `i`, consumed inner ancillas,
  the failure event, the inner radius -/
  Loc1 : ι → I → Finset S
  anc1 : ι → List Q1
  Fail : ι → Finset (Finset S)
  t1 : ℕ
  /-- outer ancillas: region, junk, dirt (events on level-1 patterns), contract numbers -/
  R2 : Q2 → Finset ι
  J2 : Q2 → Finset (Finset ι)
  D2 : Q2 → Cc → Finset (Finset ι)
  pi2 : Q2 → ℝ
  mu2 : Q2 → Finset Cc → ℝ
  /-- outer decoding events `o : Ω`: inner events of column `c` in the cone, consumed outer
  ancillas, the event "exceeds its radius", the outer radius -/
  inner2 : Ω → Cc → Finset ι
  anc2 : Ω → List Q2
  Exc : Ω → Finset (Finset S)
  t2 : ℕ
  /-- the outer ancillas delivered to the program -/
  del2 : Finset Q2

namespace TwoLevel

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq ι] [Fintype ι] [DecidableEq Q1] [DecidableEq Q2]
  [Fintype Ω]

variable (X : TwoLevel S I Cc ι Q1 Q2 Ω) (w : S → ℝ)

/-- level-1 event of the inner decoding event `e`: a consumed inner ancilla is junk or more than
`t1` of its coordinates are dirty -/
def ev1 (e : ι) : Finset (Finset S) := coneBad X.J1 X.D1 (X.Loc1 e) (X.anc1 e) X.t1

/-- level-1 weight of `e` -/
def v (e : ι) : ℝ := coneW w (X.Loc1 e) (X.anc1 e) X.pi1 X.mu1 X.t1

/-- physical sources of the cone of `e` -/
def RegE (e : ι) : Finset S := univ.biUnion (X.Loc1 e) ∪ (X.anc1 e).toFinset.biUnion X.R1

/-- the level-1 pattern of a physical fault pattern -/
def pat (F : Finset S) : Finset ι := pattern X.ev1 F

/-- the final bound: junk weights of the delivered outer ancillas plus, for every outer event,
`∑_{|A| = t2+1} μ_∪(A)` with the union of the inner events of the cone (level-1 weights `v`)
and the consumed outer ancillas -/
def U : ℝ := ∑ b ∈ X.del2, X.pi2 b + ∑ o, coneTail (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2

/-- the final event: some delivered outer ancilla is junk, or some outer event exceeds its
radius -/
def Final : Finset (Finset S) :=
  univ.filter (fun F => (∃ b ∈ X.del2, X.pat F ∈ X.J2 b) ∨ ∃ o, F ∈ X.Exc o)

/-- The hypotheses. See REPORT5 for their classification. -/
structure Hyp : Prop where
  w_nonneg : ∀ s, 0 ≤ w s
  A1_contract : ∀ a, Contract w (X.R1 a) (X.J1 a) (X.D1 a) (X.pi1 a) (X.mu1 a)
  A1_pi : ∀ a, 0 ≤ X.pi1 a
  A1_mu : ∀ a A, 0 ≤ X.mu1 a A
  A1_disj : ∀ a b, a ≠ b → Disjoint (X.R1 a) (X.R1 b)
  E_nodup : ∀ e, (X.anc1 e).Nodup
  E_loc : ∀ e i i', i ≠ i' → Disjoint (X.Loc1 e i) (X.Loc1 e i')
  E_locanc : ∀ e, ∀ a ∈ X.anc1 e, ∀ i, Disjoint (X.Loc1 e i) (X.R1 a)
  E_D1 : ∀ e, ∀ F ∈ X.Fail e, (∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
    X.t1 < (dirtSet (X.Loc1 e) (X.anc1 e) X.D1 F).card
  E_disj : ∀ e e', e ≠ e' → Disjoint (X.RegE e) (X.RegE e')
  B_contract : ∀ b, Contract (X.v w) (X.R2 b) (X.J2 b) (X.D2 b) (X.pi2 b) (X.mu2 b)
  B_disj : ∀ a b, a ≠ b → Disjoint (X.R2 a) (X.R2 b)
  O_nodup : ∀ o, (X.anc2 o).Nodup
  O_col : ∀ o c c', c ≠ c' → Disjoint (X.inner2 o c) (X.inner2 o c')
  O_locanc : ∀ o, ∀ b ∈ X.anc2 o, ∀ c, Disjoint (X.inner2 o c) (X.R2 b)
  O_del : ∀ o, ∀ b ∈ X.anc2 o, b ∈ X.del2
  O_D1 : ∀ o, ∀ F ∈ X.Exc o, (∃ b ∈ X.anc2 o, X.pat F ∈ X.J2 b) ∨
    X.t2 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨ ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
      ∃ b ∈ X.anc2 o, X.pat F ∈ X.D2 b c)).card

lemma mem_pat {F : Finset S} {e : ι} : e ∈ X.pat F ↔ F ∈ X.ev1 e := by
  unfold pat pattern; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable {X w}

lemma v_nonneg (hX : X.Hyp w) (e : ι) : 0 ≤ X.v w e :=
  coneW_nonneg hX.w_nonneg _ _ hX.A1_pi hX.A1_mu _

/-- Step 2 of the chain: every inner decoding event has a physical cover of its level-1 event
inside its cone, with weight `≤ v e`. -/
theorem inner_cover (hX : X.Hyp w) (e : ι) :
    ∃ GG : Finset (Finset S), Covered (X.ev1 e) GG ∧ (∀ G ∈ GG, G ⊆ X.RegE e) ∧
      weight w GG ≤ X.v w e :=
  cone_bad hX.w_nonneg (hX.E_nodup e) (hX.E_loc e) (hX.E_locanc e)
    (fun a _ b _ h => hX.A1_disj a b h) (fun a _ => hX.A1_contract a) X.t1

/-- The level-1 events are jointly covered with the product weights (disjoint cones). -/
theorem level1_joint (hX : X.Hyp w) (H : Finset ι) :
    ∃ GH : Finset (Finset S), Covered (allE X.ev1 H) GH ∧ weight w GH ≤ wpow (X.v w) H := by
  classical
  choose GE cGE sGE wGE using inner_cover hX
  obtain ⟨GH, c, -, wt⟩ := allE_cover (w := w) (e := X.ev1) GE X.RegE hX.E_disj cGE sGE H
  refine ⟨GH, c, ?_⟩
  rw [wt]
  exact Finset.prod_le_prod (fun e _ => weight_nonneg hX.w_nonneg _) (fun e _ => wGE e)

/-- the final event on level-1 patterns -/
def Final1 (X : TwoLevel S I Cc ι Q1 Q2 Ω) : Finset (Finset ι) :=
  univ.filter (fun Y => (∃ b ∈ X.del2, Y ∈ X.J2 b) ∨
    ∃ o, Y ∈ coneTailEv X.J2 X.D2 (X.inner2 o) (X.anc2 o) X.t2)

/-- Step 3 at level 1: the final level-1 event is covered by sets of level-1 events with
level-1 weight `≤ U`. -/
theorem final1_cover (hX : X.Hyp w) :
    ∃ HH : Finset (Finset ι), Covered (Final1 X) HH ∧ weight (X.v w) HH ≤ X.U w := by
  classical
  have hv := v_nonneg hX
  have hJ2 : ∀ b, ∃ E : Finset (Finset ι), Covered (X.J2 b) E ∧ (∀ G ∈ E, G ⊆ X.R2 b) ∧
      weight (X.v w) E ≤ X.pi2 b := fun b => (hX.B_contract b).1
  choose EJ cEJ _sEJ wEJ using hJ2
  have hT : ∀ o, ∃ GG : Finset (Finset ι),
      Covered (coneTailEv X.J2 X.D2 (X.inner2 o) (X.anc2 o) X.t2) GG ∧
      (∀ G ∈ GG, G ⊆ univ.biUnion (X.inner2 o) ∪ (X.anc2 o).toFinset.biUnion X.R2) ∧
      weight (X.v w) GG ≤ coneTail (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2 :=
    fun o => cone_tail hv (hX.O_nodup o) (hX.O_col o) (hX.O_locanc o)
      (fun a _ b _ h => hX.B_disj a b h) (fun b _ => hX.B_contract b) X.t2
  choose TF cTF _sTF wTF using hT
  refine ⟨X.del2.biUnion EJ ∪ univ.biUnion TF, fun Y hY => ?_, ?_⟩
  · rcases (Finset.mem_filter.mp hY).2 with ⟨b, hb, hYb⟩ | ⟨o, ho⟩
    · obtain ⟨G, hG, hGY⟩ := cEJ b Y hYb
      exact ⟨G, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb, hG⟩), hGY⟩
    · obtain ⟨G, hG, hGY⟩ := cTF o Y ho
      exact ⟨G, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, hG⟩),
        hGY⟩
  · unfold U
    refine (L2_weight_union hv _ _).trans (add_le_add ?_ ?_)
    · exact (weight_biUnion_le hv _ _).trans (Finset.sum_le_sum fun b _ => wEJ b)
    · exact (weight_biUnion_le hv _ _).trans (Finset.sum_le_sum fun o _ => wTF o)

/-- (D1) turns the physical final event into an event on level-1 patterns. -/
theorem final_sub (hX : X.Hyp w) {F : Finset S} (hF : F ∈ X.Final) : X.pat F ∈ Final1 X := by
  unfold Final1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hF).2 with h | ⟨o, ho⟩
  · exact Or.inl h
  · rcases hX.O_D1 o F ho with ⟨b, hb, hj⟩ | hcard
    · exact Or.inl ⟨b, hX.O_del o b hb, hj⟩
    · by_cases hj : ∃ b ∈ X.anc2 o, X.pat F ∈ X.J2 b
      · obtain ⟨b, hb, hj⟩ := hj
        exact Or.inl ⟨b, hX.O_del o b hb, hj⟩
      · refine Or.inr ⟨o, mem_coneTailEv.mpr ⟨fun b hb h => hj ⟨b, hb, h⟩,
          lt_of_lt_of_le hcard (Finset.card_le_card fun c hc => ?_)⟩⟩
        obtain ⟨-, h⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases h with ⟨e, he, h⟩ | h
        · refine Or.inl ⟨e, he, (X.mem_pat).mpr (mem_coneBad.mpr ?_)⟩
          rcases h with h | h
          · exact hX.E_D1 e F h
          · exact Or.inl h
        · exact Or.inr h

/-- THE TWO-LEVEL CLOSURE THEOREM, cover form: the event "some delivered outer ancilla is junk
or some outer decoding event exceeds its radius" is covered by a family of sets of PHYSICAL
sources of weight `≤ U`. -/
theorem closure_cover (hX : X.Hyp w) :
    ∃ GG : Finset (Finset S), Covered X.Final GG ∧ weight w GG ≤ X.U w := by
  classical
  obtain ⟨HH, cHH, wHH⟩ := final1_cover hX
  choose GH cGH wGH using level1_joint hX
  have h1 : Covered1 X.ev1 X.Final HH := by
    intro F hF
    exact covered1_of_level1 cHH F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, final_sub hX hF⟩)
  obtain ⟨cov, -, wt⟩ := subst_joint (T := univ) hX.w_nonneg h1 GH (fun H _ => cGH H)
    (fun H _ G _ => Finset.subset_univ G) (fun H _ => wGH H)
  exact ⟨_, cov, wt.trans wHH⟩

/-- THE TWO-LEVEL CLOSURE THEOREM, probability form: for every local-stochastic law with
weights `w` on the physical sources, `Pr[Final] ≤ U`. -/
theorem closure_pr {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hX : X.Hyp w) :
    Pr P X.Final ≤ X.U w := by
  obtain ⟨GG, c, wt⟩ := closure_cover hX
  exact (L1_cover_bound hP hLS c).trans wt

end TwoLevel

/-! ## Part 3. The ancilla contracts from the tree theorems -/

section Trees

variable {S I Cc ι : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq ι] [Fintype ι]

/-- Inner ancilla: the root block of a per-node, disjoint-source tree (stage 3/T2). -/
theorem inner_anc_of_tree {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : Phys S I) (t : NTree I)
    (hbase : ∀ a b : Addr, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (hadm : AdmN t) (hg : GoodN ph w t []) (s : Bool) :
    Contract w (srcN ph t []) ((blkN ph t []).1 s) ((blkN ph t []).2 s)
      ((numsN t).1 s) ((numsN t).2 s) :=
  tree_contract_node_addr hw ph hbase t [] hadm hg s

/-- Outer ancilla: the root block of a shared two-sector tree whose sources are the level-1
events (T1/T3); its whole dirt `old ∪ last` has a plain contract. -/
theorem outer_anc_of_tree {v : ι → ℝ} (hv : ∀ e, 0 ≤ v e) (ph : TPhys ι Cc) (t : TTree Cc)
    (hbase : ∀ a b : SAddr Cc, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (hadm : AdmT t) (hg : GoodT ph v t []) (s : Bool) :
    Contract v (oldT ph t [] ∪ univ.biUnion (lastT ph t [])) ((blkT ph t []).1 s)
      (fun c => (blkT ph t []).2.1 s c ∪ (blkT ph t []).2.2 s c)
      ((numsT t).1 s) (wholeMu ((numsT t).2 s)) :=
  (tree_contract_two_addr hv ph hbase t [] hadm hg s).whole hv

variable {Q1 Q2 Ω : Type*} [DecidableEq Q1] [DecidableEq Q2] [Fintype Ω]

/-- The closure theorem with the ancilla contracts supplied by the tree theorems: inner
ancilla `a` is the root block (sector `sA a`) of the tree `tA a` on `phA a`; outer ancilla `b`
is the root block (sector `sB b`) of the shared tree `tB b` on `phB b`, whose sources are the
level-1 events with weights `v`. -/
theorem closure_trees (X : TwoLevel S I Cc ι Q1 Q2 Ω) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (tA : Q1 → NTree I) (phA : Q1 → Phys S I) (sA : Q1 → Bool)
    (hAb : ∀ q, ∀ a b : Addr, a ≠ b → Disjoint ((phA q).base a) ((phA q).base b))
    (hAadm : ∀ q, AdmN (tA q)) (hAg : ∀ q, GoodN (phA q) w (tA q) [])
    (eR1 : ∀ q, X.R1 q = srcN (phA q) (tA q) [])
    (eJ1 : ∀ q, X.J1 q = (blkN (phA q) (tA q) []).1 (sA q))
    (eD1 : ∀ q, X.D1 q = (blkN (phA q) (tA q) []).2 (sA q))
    (epi1 : ∀ q, X.pi1 q = (numsN (tA q)).1 (sA q))
    (emu1 : ∀ q, X.mu1 q = (numsN (tA q)).2 (sA q))
    (tB : Q2 → TTree Cc) (phB : Q2 → TPhys ι Cc) (sB : Q2 → Bool)
    (hBb : ∀ q, ∀ a b : SAddr Cc, a ≠ b → Disjoint ((phB q).base a) ((phB q).base b))
    (hBadm : ∀ q, AdmT (tB q)) (hBg : ∀ q, GoodT (phB q) (X.v w) (tB q) [])
    (eR2 : ∀ q, X.R2 q = oldT (phB q) (tB q) [] ∪ univ.biUnion (lastT (phB q) (tB q) []))
    (eJ2 : ∀ q, X.J2 q = (blkT (phB q) (tB q) []).1 (sB q))
    (eD2 : ∀ q, X.D2 q = fun c => (blkT (phB q) (tB q) []).2.1 (sB q) c ∪
      (blkT (phB q) (tB q) []).2.2 (sB q) c)
    (epi2 : ∀ q, X.pi2 q = (numsT (tB q)).1 (sB q))
    (emu2 : ∀ q, X.mu2 q = wholeMu ((numsT (tB q)).2 (sB q)))
    (A1_disj : ∀ a b, a ≠ b → Disjoint (X.R1 a) (X.R1 b))
    (E_nodup : ∀ e, (X.anc1 e).Nodup)
    (E_loc : ∀ e i i', i ≠ i' → Disjoint (X.Loc1 e i) (X.Loc1 e i'))
    (E_locanc : ∀ e, ∀ a ∈ X.anc1 e, ∀ i, Disjoint (X.Loc1 e i) (X.R1 a))
    (E_D1 : ∀ e, ∀ F ∈ X.Fail e, (∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
      X.t1 < (dirtSet (X.Loc1 e) (X.anc1 e) X.D1 F).card)
    (E_disj : ∀ e e', e ≠ e' → Disjoint (X.RegE e) (X.RegE e'))
    (B_disj : ∀ a b, a ≠ b → Disjoint (X.R2 a) (X.R2 b))
    (O_nodup : ∀ o, (X.anc2 o).Nodup)
    (O_col : ∀ o c c', c ≠ c' → Disjoint (X.inner2 o c) (X.inner2 o c'))
    (O_locanc : ∀ o, ∀ b ∈ X.anc2 o, ∀ c, Disjoint (X.inner2 o c) (X.R2 b))
    (O_del : ∀ o, ∀ b ∈ X.anc2 o, b ∈ X.del2)
    (O_D1 : ∀ o, ∀ F ∈ X.Exc o, (∃ b ∈ X.anc2 o, X.pat F ∈ X.J2 b) ∨
      X.t2 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨
        ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨ ∃ b ∈ X.anc2 o, X.pat F ∈ X.D2 b c)).card) :
    Pr P X.Final ≤ X.U w := by
  have A1_pi : ∀ a, 0 ≤ X.pi1 a := fun a => by
    rw [epi1 a]; exact (numsN_nonneg (tA a) (hAadm a)).1 _
  have A1_mu : ∀ a A, 0 ≤ X.mu1 a A := fun a A => by
    rw [emu1 a]; exact (numsN_nonneg (tA a) (hAadm a)).2 _ A
  have hv : ∀ e, 0 ≤ X.v w e := fun e => coneW_nonneg hw _ _ A1_pi A1_mu _
  refine TwoLevel.closure_pr hP hLS
    { w_nonneg := hw
      A1_contract := fun a => by
        rw [eR1 a, eJ1 a, eD1 a, epi1 a, emu1 a]
        exact inner_anc_of_tree hw (phA a) (tA a) (hAb a) (hAadm a) (hAg a) (sA a)
      A1_pi := A1_pi
      A1_mu := A1_mu
      A1_disj := A1_disj
      E_nodup := E_nodup
      E_loc := E_loc
      E_locanc := E_locanc
      E_D1 := E_D1
      E_disj := E_disj
      B_contract := fun b => by
        rw [eR2 b, eJ2 b, eD2 b, epi2 b, emu2 b]
        exact outer_anc_of_tree hv (phB b) (tB b) (hBb b) (hBadm b) (hBg b) (sB b)
      B_disj := B_disj
      O_nodup := O_nodup
      O_col := O_col
      O_locanc := O_locanc
      O_del := O_del
      O_D1 := O_D1 }

end Trees

end Closure

#print axioms Closure.multi_weight
#print axioms Closure.tail_multi
#print axioms Closure.loc_contract
#print axioms Closure.cone_tail
#print axioms Closure.cone_bad
#print axioms Closure.TwoLevel.level1_joint
#print axioms Closure.TwoLevel.final1_cover
#print axioms Closure.TwoLevel.closure_cover
#print axioms Closure.TwoLevel.closure_pr
#print axioms Closure.closure_trees

end FTQC
