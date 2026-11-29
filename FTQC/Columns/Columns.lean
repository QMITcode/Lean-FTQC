/-
Stage 6, G1: the program part of the two-level closure with OVERLAPPING CONES INSIDE A COLUMN.

No level-1 local-stochastic statement over all inner events is used. Inside one column the
inner decoding events are alternatives: the column is dirty if SOME of its events is bad, and
the cover of this union is the union of the covers (L2, weights add), with no condition on how
the cones of the events of one column overlap. Across columns the covers are multiplied (L3),
which needs only that the COLUMN SETS `Col c` of distinct columns are disjoint.

The outer ancillas enter through LOCAL contracts (`LContract`): an old region `T` and
latest-step sources `L c`; the cover of "`A ⊆ D`" lies inside `T ∪ ⋃_{c∈A} L c`. A joint
(old, last) contract of the shared tree gives such a local contract for the whole dirt
(`lc_of_c2`). Different processes of a union may then share sources at the SAME coordinate
through their local parts (`LDisj`).

Built on stages 1-5, all unchanged.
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
import FTQC.Columns.Closure

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Columns

open CoverAlgebra FilterCalculus Stage3 Substitution Shared Closure

/-! ## Local contracts -/

section Local

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C]

/-- A LOCAL contract on the old region `T` with latest-step sources `L c`: the junk `J` is
covered inside `T` with weight `≤ π`; for nonempty `A`, "not `J` and `A ⊆ D`" is covered
inside `T ∪ ⋃_{c∈A} L c` with weight `≤ μ(A)`. -/
def LContract (w : S → ℝ) (T : Finset S) (L : C → Finset S) (J : Finset (Finset S))
    (D : C → Finset (Finset S)) (pi : ℝ) (mu : Finset C → ℝ) : Prop :=
  (∃ E : Finset (Finset S), Covered J E ∧ (∀ G ∈ E, G ⊆ T) ∧ weight w E ≤ pi) ∧
  ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
    Covered (momEv J D A) E ∧ (∀ G ∈ E, G ⊆ T ∪ A.biUnion L) ∧ weight w E ≤ mu A

/-- A joint (old, last) contract gives a local contract for the whole dirt `D1 ∪ D2`. -/
theorem lc_of_c2 {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {T : Finset S}
    {L : C → Finset S} {J : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)} {pi : ℝ}
    {mu : Finset C → Finset C → ℝ} (h : Contract2 w T L J D1 D2 pi mu) :
    LContract w T L J (fun c => D1 c ∪ D2 c) pi (wholeMu mu) :=
  ⟨h.1, fun A _ => ⟨wholeFam (jfam w T L J D1 D2 mu) A,
    wholeFam_covered (fun _ _ hd hn => (jfam_spec h hd hn).1) A,
    wholeFam_subset (fun _ _ hd hn => (jfam_spec h hd hn).2.1) A,
    wholeFam_weight hw (fun _ _ hd hn => (jfam_spec h hd hn).2.2) A⟩⟩

/-- A plain (stage-3) contract is a local contract with no latest-step sources. -/
theorem lc_of_contract {w : S → ℝ} {T : Finset S} {J : Finset (Finset S)}
    {D : C → Finset (Finset S)} {pi : ℝ} {mu : Finset C → ℝ} (h : Contract w T J D pi mu) :
    LContract w T (fun _ => ∅) J D pi mu :=
  ⟨h.1, fun A hA => let ⟨E, h1, h2, h3⟩ := h.2 A hA
    ⟨E, h1, fun G hG => (h2 G hG).trans Finset.subset_union_left, h3⟩⟩

end Local

/-! ## Unions of processes with local regions -/

section Multi

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C] {P : Type*} [DecidableEq P]

/-- region of a list of processes for the coordinate set `A` -/
def regLA (T : P → Finset S) (L : P → C → Finset S) (l : List P) (A : Finset C) : Finset S :=
  l.toFinset.biUnion (fun i => T i ∪ A.biUnion (L i))

lemma mem_regLA {T : P → Finset S} {L : P → C → Finset S} {l : List P} {A : Finset C}
    {x : S} : x ∈ regLA T L l A ↔ ∃ i ∈ l, x ∈ T i ∨ ∃ c ∈ A, x ∈ L i c := by
  unfold regLA
  simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_union]

/-- Two processes `i ≠ j` may share sources only through their latest-step parts at the SAME
coordinate. -/
def LDisj (T : P → Finset S) (L : P → C → Finset S) (i j : P) : Prop :=
  Disjoint (T i) (T j) ∧ (∀ c, Disjoint (T i) (L j c)) ∧ (∀ c, Disjoint (L i c) (T j)) ∧
  ∀ c c', c ≠ c' → Disjoint (L i c) (L j c')

theorem multi_subset_loc {E : P → Finset C → Finset (Finset S)} {T : P → Finset S}
    {L : P → C → Finset S} :
    ∀ (l : List P), (∀ j ∈ l, ∀ A, A.Nonempty → ∀ G ∈ E j A, G ⊆ T j ∪ A.biUnion (L j)) →
      ∀ A, ∀ G ∈ multiFam E l A, G ⊆ regLA T L l A := by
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
    show ∀ G ∈ splitFam (primeFam (E j)) (multiFam E l) A, G ⊆ regLA T L (j :: l) A
    refine splitFam_subset (fun A' hA' G hG x hx => ?_) (fun A' _ G hG x hx => ?_)
    · have h1 := prime_subset (T := fun A' => T j ∪ A'.biUnion (L j)) (hs j hj0) A' G hG hx
      have hA'A := Finset.mem_powerset.mp hA'
      rw [mem_regLA]
      refine ⟨j, hj0, ?_⟩
      rcases Finset.mem_union.mp h1 with h | h
      · exact Or.inl h
      · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp h
        exact Or.inr ⟨c, hA'A hc, hxc⟩
    · have h2 := ih' (A \ A') G hG hx
      rw [mem_regLA] at h2 ⊢
      obtain ⟨i, hi, h⟩ := h2
      refine ⟨i, List.mem_cons.mpr (Or.inr hi), ?_⟩
      rcases h with h | ⟨c, hc, hxc⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, (Finset.mem_sdiff.mp hc).1, hxc⟩

theorem multi_weight_loc {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {E : P → Finset C → Finset (Finset S)}
    {T : P → Finset S} {L : P → C → Finset S} {mu : P → Finset C → ℝ} :
    ∀ (l : List P), l.Nodup →
      (∀ j ∈ l, ∀ A, A.Nonempty → ∀ G ∈ E j A, G ⊆ T j ∪ A.biUnion (L j)) →
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → LDisj T L i j) →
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
    have hdis : ∀ A' ∈ A.powerset,
        Disjoint (T j ∪ A'.biUnion (L j)) (regLA T L l (A \ A')) := by
      intro A' _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_regLA] at hx2
      obtain ⟨i, hi, h2⟩ := hx2
      have hij : j ≠ i := fun h => hjl (by rw [h]; exact hi)
      obtain ⟨dTT, dTL, dLT, dLL⟩ := hR j hj0 i (up hi) hij
      rcases Finset.mem_union.mp hx1 with h1 | h1
      · rcases h2 with h2 | ⟨c, -, h2⟩
        · exact Finset.disjoint_left.mp dTT h1 h2
        · exact Finset.disjoint_left.mp (dTL c) h1 h2
      · obtain ⟨c, hc, h1⟩ := Finset.mem_biUnion.mp h1
        rcases h2 with h2 | ⟨c', hc', h2⟩
        · exact Finset.disjoint_left.mp (dLT c) h1 h2
        · have hcc : c ≠ c' := fun h => (Finset.mem_sdiff.mp hc').2 (by rw [← h]; exact hc)
          exact Finset.disjoint_left.mp (dLL c c' hcc) h1 h2
    have ih' := ih hnd' (fun j' hj' => hs j' (up hj'))
      (fun i hi j' hj' h => hR i (up hi) j' (up hj') h) (fun j' hj' => hwt j' (up hj'))
    show weight w (splitFam (primeFam (E j)) (multiFam E l) A) ≤
      ∑ A' ∈ A.powerset, prime (mu j) A' * multiMu mu l (A \ A')
    exact splitFam_weight_le hw (T1 := fun A' => T j ∪ A'.biUnion (L j))
      (T2 := fun A' => regLA T L l A')
      (prime_subset (T := fun A' => T j ∪ A'.biUnion (L j)) (hs j hj0))
      (multi_subset_loc l (fun j' hj' => hs j' (up hj'))) hdis
      (prime_weight (hwt j hj0)) ih'

variable [Fintype S] [Fintype C]

/-- Tail over coordinates of a union of processes with LOCAL contracts. -/
theorem ltail {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {T : P → Finset S} {L : P → C → Finset S}
    {J : P → Finset (Finset S)} {D : P → C → Finset (Finset S)} {pi : P → ℝ}
    {mu : P → Finset C → ℝ} (l : List P) (hnd : l.Nodup)
    (hA : ∀ j ∈ l, LContract w (T j) (L j) (J j) (D j) (pi j) (mu j))
    (hR : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → LDisj T L i j) (t : ℕ) :
    ∃ GG : Finset (Finset S), Covered (tailMulti J D l t) GG ∧
      (∀ G ∈ GG, G ⊆ regLA T L l univ) ∧
      weight w GG ≤ ∑ A ∈ powersetCard (t + 1) (univ : Finset C), multiMu mu l A := by
  classical
  have hE : ∀ j ∈ l, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv (J j) (D j) A) E ∧ (∀ G ∈ E, G ⊆ T j ∪ A.biUnion (L j)) ∧
      weight w E ≤ mu j A := fun j hj A hA' => (hA j hj).2 A hA'
  choose! E hEc hEs hEw using hE
  refine ⟨(powersetCard (t + 1) (univ : Finset C)).biUnion (multiFam E l),
    covered_biUnion (Ev := multiEv J D l) (fun F hF => ?_)
      (fun A _ => multi_covered l hEc A), fun G hG => ?_, ?_⟩
  · obtain ⟨-, hJ, hcard⟩ := Finset.mem_filter.mp hF
    obtain ⟨A, hA', hAc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
      mem_multiEv.mpr ⟨hJ, fun c hc => (Finset.mem_filter.mp (hA' hc)).2⟩⟩
  · obtain ⟨A, -, hG'⟩ := Finset.mem_biUnion.mp hG
    intro x hx
    have h := multi_subset_loc l hEs A G hG' hx
    rw [mem_regLA] at h ⊢
    obtain ⟨i, hi, h⟩ := h
    refine ⟨i, hi, ?_⟩
    rcases h with h | ⟨c, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, Finset.mem_univ _, h⟩
  · exact (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun A _ => multi_weight_loc hw l hnd hEs hR hEw A)

end Multi

/-! ## The column process: alternatives inside a column, products across columns -/

section Column

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] {ι : Type*}

/-- "some inner event of `E` is bad" -/
def anyEv (ev : ι → Finset (Finset S)) (E : Finset ι) : Finset (Finset S) :=
  univ.filter (fun F => ∃ e ∈ E, F ∈ ev e)

lemma mem_anyEv {ev : ι → Finset (Finset S)} {E : Finset ι} {F : Finset S} :
    F ∈ anyEv ev E ↔ ∃ e ∈ E, F ∈ ev e := by
  unfold anyEv; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- column moment `∏_{c ∈ A} ∑_{e ∈ E c} v e` -/
def colMu (v : ι → ℝ) (E : C → Finset ι) (A : Finset C) : ℝ := ∏ c ∈ A, ∑ e ∈ E c, v e

/-- Every inner event `e` has a cover of its bad event `ev e` inside its cone `reg e`, with
weight `≤ v e`. NOTHING is assumed about how different cones overlap. -/
def ConeCov (w : S → ℝ) (ev : ι → Finset (Finset S)) (reg : ι → Finset S) (v : ι → ℝ) :
    Prop :=
  ∀ e, ∃ GG : Finset (Finset S), Covered (ev e) GG ∧ (∀ G ∈ GG, G ⊆ reg e) ∧ weight w GG ≤ v e

/-- Alternatives (L2): "some event of `E` is bad" is covered inside the union of their cones
with weight `≤ ∑_{e∈E} v e`, whatever the overlaps of the cones. -/
theorem any_cover {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v) (E : Finset ι) :
    ∃ GG : Finset (Finset S), Covered (anyEv ev E) GG ∧ (∀ G ∈ GG, G ⊆ E.biUnion reg) ∧
      weight w GG ≤ ∑ e ∈ E, v e := by
  classical
  choose GG cGG sGG wGG using hc
  refine ⟨E.biUnion GG, covered_biUnion (Ev := ev) (fun F hF => mem_anyEv.mp hF)
    (fun e _ => cGG e), fun G hG => ?_,
    (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun e _ => wGG e)⟩
  obtain ⟨e, he, hG'⟩ := Finset.mem_biUnion.mp hG
  exact (sGG e G hG').trans (Finset.subset_biUnion_of_mem reg he)

/-- Union inside each column (L2), product across columns (L3): if every cone of an event of
column `c` lies in `Col c` and the `Col c` are pairwise disjoint, then "every column of `A` has
a bad event" is covered inside `⋃_{c∈A} Col c` with weight `≤ ∏_{c∈A} ∑_{e∈E c} v e`. -/
theorem col_cover {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v) (E : C → Finset ι)
    (Col : C → Finset S) (hsub : ∀ c, ∀ e ∈ E c, reg e ⊆ Col c)
    (hdis : ∀ c c', c ≠ c' → Disjoint (Col c) (Col c')) (A : Finset C) :
    ∃ GG : Finset (Finset S), Covered (momEv ∅ (fun c => anyEv ev (E c)) A) GG ∧
      (∀ G ∈ GG, G ⊆ A.biUnion Col) ∧ weight w GG ≤ colMu v E A := by
  classical
  choose GC cGC sGC wGC using fun c => any_cover hw hc (E c)
  have sGC' : ∀ c, ∀ G ∈ GC c, G ⊆ Col c := fun c G hG =>
    (sGC c G hG).trans (Finset.biUnion_subset.mpr (hsub c))
  obtain ⟨GH, cGH, sGH, wGH⟩ :=
    allE_cover (w := w) (e := fun c => anyEv ev (E c)) GC Col hdis cGC sGC' A
  refine ⟨GH, fun F hF => cGH F (mem_allE.mpr fun c hc' => (mem_momEv.mp hF).2 c hc'), sGH, ?_⟩
  rw [wGH]
  exact Finset.prod_le_prod (fun c _ => weight_nonneg hw _) (fun c _ => wGC c)

/-- The column process has a local contract with empty old region, latest-step sources
`Col`, no junk, and moment `colMu`. -/
theorem col_lcontract {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v) (E : C → Finset ι)
    (Col : C → Finset S) (hsub : ∀ c, ∀ e ∈ E c, reg e ⊆ Col c)
    (hdis : ∀ c c', c ≠ c' → Disjoint (Col c) (Col c')) :
    LContract w ∅ Col ∅ (fun c => anyEv ev (E c)) 0 (colMu v E) := by
  refine ⟨⟨∅, fun F hF => by simp at hF, fun G hG => by simp at hG, by simp [weight]⟩,
    fun A _ => ?_⟩
  obtain ⟨GG, cv, sb, wt⟩ := col_cover hw hc E Col hsub hdis A
  exact ⟨GG, cv, fun G hG => (sb G hG).trans Finset.subset_union_right, wt⟩

end Column

/-! ## G1: the program part of an outer event -/

section Program

variable {S : Type*} [DecidableEq S] [Fintype S] {C : Type*} [DecidableEq C] [Fintype C]
  {ι : Type*} {Q : Type*} [DecidableEq Q]

/-- processes of an outer event: `none` = the column process, `some b` = consumed ancilla -/
def pT (T : Q → Finset S) (j : Option Q) : Finset S := j.elim ∅ T
def pL (Col : C → Finset S) (L : Q → C → Finset S) (j : Option Q) : C → Finset S :=
  j.elim Col L
def pD (D0 : C → Finset (Finset S)) (D : Q → C → Finset (Finset S)) (j : Option Q) :
    C → Finset (Finset S) := j.elim D0 D
def pMu (mu0 : Finset C → ℝ) (mu : Q → Finset C → ℝ) (j : Option Q) : Finset C → ℝ :=
  j.elim mu0 mu

/-- the dirty columns of an outer event: some inner event of the column is bad, or a consumed
outer ancilla is dirty there -/
def progDirt (ev : ι → Finset (Finset S)) (inner : C → Finset ι) (anc : List Q)
    (D : Q → C → Finset (Finset S)) (F : Finset S) : Finset C :=
  univ.filter (fun c => (∃ e ∈ inner c, F ∈ ev e) ∨ ∃ a ∈ anc, F ∈ D a c)

/-- no consumed outer ancilla junk, and more than `t` columns dirty -/
def progEv (ev : ι → Finset (Finset S)) (inner : C → Finset ι) (J : Q → Finset (Finset S))
    (D : Q → C → Finset (Finset S)) (anc : List Q) (t : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => (∀ a ∈ anc, F ∉ J a) ∧ t < (progDirt ev inner anc D F).card)

lemma mem_progEv {ev : ι → Finset (Finset S)} {inner : C → Finset ι}
    {J : Q → Finset (Finset S)} {D : Q → C → Finset (Finset S)} {anc : List Q} {t : ℕ}
    {F : Finset S} : F ∈ progEv ev inner J D anc t ↔
      (∀ a ∈ anc, F ∉ J a) ∧ t < (progDirt ev inner anc D F).card := by
  unfold progEv; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- the program weight of an outer event: `∑_{|A| = t+1} μ_∪(A)`, `μ_∪` the moment of the union
of the column process (`colMu`) and the consumed outer ancillas -/
def progW (v : ι → ℝ) (inner : C → Finset ι) (anc : List Q) (mu : Q → Finset C → ℝ) (t : ℕ) :
    ℝ :=
  ∑ A ∈ powersetCard (t + 1) (univ : Finset C), multiMu (pMu (colMu v inner) mu) (procs anc) A

/-- G1. The program part of an outer event with overlapping cones inside a column. Assume:
* every inner event has a cover of its bad event inside its cone with weight `≤ v e`
  (`ConeCov`; nothing about overlaps);
* the cones of the events of column `c` lie in `Col c`, and the `Col c` are pairwise
  disjoint (columns, not events);
* the consumed outer ancillas (a list without repetitions) have local contracts on
  `(T a, L a)`; each old region `T a` is disjoint from every `Col c`; each latest-step set
  `L a c'` is disjoint from `Col c` for `c ≠ c'` (it MAY meet `Col c'`);
* distinct consumed outer ancillas share sources at most through latest-step parts at the same
  column (`LDisj`).
Then "no consumed outer ancilla junk and more than `t` columns dirty" is covered inside the
program columns and the ancilla regions, with weight `≤ progW`. -/
theorem prog_tail {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {ev : ι → Finset (Finset S)}
    {reg : ι → Finset S} {v : ι → ℝ} (hc : ConeCov w ev reg v) {inner : C → Finset ι}
    (Col : C → Finset S) (hsub : ∀ c, ∀ e ∈ inner c, reg e ⊆ Col c)
    (hdis : ∀ c c', c ≠ c' → Disjoint (Col c) (Col c'))
    {T : Q → Finset S} {L : Q → C → Finset S} {J : Q → Finset (Finset S)}
    {D : Q → C → Finset (Finset S)} {pi : Q → ℝ} {mu : Q → Finset C → ℝ} {anc : List Q}
    (hnd : anc.Nodup) (hA : ∀ a ∈ anc, LContract w (T a) (L a) (J a) (D a) (pi a) (mu a))
    (hTcol : ∀ a ∈ anc, ∀ c, Disjoint (Col c) (T a))
    (hLcol : ∀ a ∈ anc, ∀ c c', c ≠ c' → Disjoint (Col c) (L a c'))
    (hanc : ∀ a ∈ anc, ∀ b ∈ anc, a ≠ b → LDisj T L a b) (t : ℕ) :
    ∃ GG : Finset (Finset S), Covered (progEv ev inner J D anc t) GG ∧
      (∀ G ∈ GG, G ⊆ univ.biUnion Col ∪ anc.toFinset.biUnion (fun a => T a ∪ univ.biUnion (L a))) ∧
      weight w GG ≤ progW v inner anc mu t := by
  classical
  have hcon : ∀ j ∈ procs anc, LContract w (pT T j) (pL Col L j) (oJ J j)
      (pD (fun c => anyEv ev (inner c)) D j) (oPi pi j) (pMu (colMu v inner) mu j) := by
    intro j hj
    cases j with
    | none => exact col_lcontract hw hc inner Col hsub hdis
    | some a => exact hA a (mem_procs_some.mp hj)
  have hnd' : (procs anc).Nodup := by
    unfold procs
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact List.Nodup.map (fun a b h => Option.some.inj h) hnd
  have hR : ∀ i ∈ procs anc, ∀ j ∈ procs anc, i ≠ j → LDisj (pT T) (pL Col L) i j := by
    intro i hi j hj hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some b =>
        have hb := mem_procs_some.mp hj
        exact ⟨Finset.disjoint_empty_left _, fun c => Finset.disjoint_empty_left _,
          fun c => hTcol b hb c, fun c c' h => hLcol b hb c c' h⟩
    | some a =>
      have ha := mem_procs_some.mp hi
      cases j with
      | none =>
        exact ⟨Finset.disjoint_empty_right _, fun c => (hTcol a ha c).symm,
          fun c => Finset.disjoint_empty_right _, fun c c' h => (hLcol a ha c' c h.symm).symm⟩
      | some b =>
        exact hanc a ha b (mem_procs_some.mp hj) (fun h => hij (by rw [h]))
  obtain ⟨GG, cov, sub, wt⟩ := ltail hw (procs anc) hnd' hcon hR t
  refine ⟨GG, fun F hF => cov F ?_, fun G hG x hx => ?_, wt⟩
  · obtain ⟨hJ, hcard⟩ := mem_progEv.mp hF
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_, lt_of_lt_of_le hcard
      (Finset.card_le_card fun c hc' => ?_)⟩
    · cases j with
      | none => simp [oJ]
      | some a => exact hJ a (mem_procs_some.mp hj)
    · obtain ⟨-, h⟩ := Finset.mem_filter.mp hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h with h | ⟨a, ha, haF⟩
      · exact ⟨none, List.mem_cons.mpr (Or.inl rfl), mem_anyEv.mpr h⟩
      · exact ⟨some a, mem_procs_some.mpr ha, haF⟩
  · have h := sub G hG hx
    rw [mem_regLA] at h
    obtain ⟨j, hj, h⟩ := h
    cases j with
    | none =>
      rcases h with h | ⟨c, -, h⟩
      · simp [pT] at h
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)
    | some a =>
      have ha := mem_procs_some.mp hj
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, List.mem_toFinset.mpr ha, ?_⟩)
      rcases h with h | ⟨c, -, h⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)

end Program

end Columns

#print axioms Columns.lc_of_c2
#print axioms Columns.multi_weight_loc
#print axioms Columns.ltail
#print axioms Columns.any_cover
#print axioms Columns.col_cover
#print axioms Columns.col_lcontract
#print axioms Columns.prog_tail

end FTQC
