/-
Stage 4, part 2: one check with shared sources and `K` attempts, at the level of contracts.

The contract shape that is reproduced by a check is the JOINT (old, last) contract
`Contract2 w T L J D1 D2 π μ`:
* `J` is covered inside `T` with weight `≤ π`;
* for disjoint `A, A'` (not both empty), "not `J`, `A ⊆ D1`, `A' ⊆ D2`" is covered inside
  `T ∪ ⋃_{c ∈ A'} L c` with weight `≤ μ(A, A')`.
The delivered block of a check has `D1` = delivered inherited dirt, `D2` = delivered fresh
dirt, `T` = union over the attempts of everything except the step's fresh-dirt sources, and
`L c = ⋃_k Src_k c` (the fresh-dirt sources of coordinate `c` over ALL attempts).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Shared.Shared

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Joint contracts -/

section Contracts

variable [Fintype S]

/-- Joint (old, last) contract on the region `T` with latest-step sources `L`. -/
def Contract2 (w : S → ℝ) (T : Finset S) (L : C → Finset S) (J : Finset (Finset S))
    (D1 D2 : C → Finset (Finset S)) (pi : ℝ) (mu : Finset C → Finset C → ℝ) : Prop :=
  (∃ E : Finset (Finset S), Covered J E ∧ (∀ G ∈ E, G ⊆ T) ∧ weight w E ≤ pi) ∧
  ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty → ∃ E : Finset (Finset S),
    Covered (jointEv J D1 D2 A A') E ∧ (∀ G ∈ E, G ⊆ T ∪ A'.biUnion L) ∧ weight w E ≤ mu A A'

/-- chosen joint family -/
noncomputable def jfam (w : S → ℝ) (T : Finset S) (L : C → Finset S) (J : Finset (Finset S))
    (D1 D2 : C → Finset (Finset S)) (mu : Finset C → Finset C → ℝ) (A A' : Finset C) :
    Finset (Finset S) :=
  pick fun E => Covered (jointEv J D1 D2 A A') E ∧ (∀ G ∈ E, G ⊆ T ∪ A'.biUnion L) ∧
    weight w E ≤ mu A A'

lemma jfam_spec {w : S → ℝ} {T : Finset S} {L : C → Finset S} {J : Finset (Finset S)}
    {D1 D2 : C → Finset (Finset S)} {pi : ℝ} {mu : Finset C → Finset C → ℝ}
    (h : Contract2 w T L J D1 D2 pi mu) {A A' : Finset C} (hd : Disjoint A A')
    (hn : (A ∪ A').Nonempty) :
    Covered (jointEv J D1 D2 A A') (jfam w T L J D1 D2 mu A A') ∧
    (∀ G ∈ jfam w T L J D1 D2 mu A A', G ⊆ T ∪ A'.biUnion L) ∧
    weight w (jfam w T L J D1 D2 mu A A') ≤ mu A A' :=
  pick_spec (h.2 A A' hd hn)

/-- A joint contract gives a plain (stage-3) contract for the whole dirt `D1 ∪ D2`, with
`μ_whole(A) = ∑_{A2 ⊆ A} μ'(A2, A \ A2)`. -/
theorem Contract2.whole [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {T : Finset S}
    {L : C → Finset S} {J : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)} {pi : ℝ}
    {mu : Finset C → Finset C → ℝ} (h : Contract2 w T L J D1 D2 pi mu) :
    Contract w (T ∪ univ.biUnion L) J (fun c => D1 c ∪ D2 c) pi (wholeMu mu) := by
  refine ⟨?_, fun A _ => ?_⟩
  · obtain ⟨E, h1, h2, h3⟩ := h.1
    exact ⟨E, h1, fun G hG => (h2 G hG).trans Finset.subset_union_left, h3⟩
  · refine ⟨wholeFam (jfam w T L J D1 D2 mu) A,
      wholeFam_covered (fun A A' hd hn => (jfam_spec h hd hn).1) A, fun G hG => ?_,
      wholeFam_weight hw (fun A A' hd hn => (jfam_spec h hd hn).2.2) A⟩
    exact (wholeFam_subset (fun A A' hd hn => (jfam_spec h hd hn).2.1) A G hG).trans
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))

/-- Adding an event to the junk flag of a joint contract. -/
theorem Contract2.add_junk {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {T : Finset S} {L : C → Finset S}
    {J X : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)} {pi r : ℝ}
    {mu : Finset C → Finset C → ℝ} (hc : Contract2 w T L J D1 D2 pi mu)
    (hX : ∃ E : Finset (Finset S), Covered X E ∧ (∀ G ∈ E, G ⊆ T) ∧ weight w E ≤ r) :
    Contract2 w T L (J ∪ X) D1 D2 (pi + r) mu := by
  obtain ⟨E1, c1, s1, w1⟩ := hc.1
  obtain ⟨E2, c2, s2, w2⟩ := hX
  refine ⟨⟨E1 ∪ E2, L2_cover_union c1 c2, fun G hG => ?_,
    (L2_weight_union hw E1 E2).trans (add_le_add w1 w2)⟩, fun A A' hd hn => ?_⟩
  · rcases Finset.mem_union.mp hG with h | h
    · exact s1 G h
    · exact s2 G h
  · obtain ⟨E, c, sE, wE⟩ := hc.2 A A' hd hn
    exact ⟨E, covered_mono (jointEv_anti Finset.subset_union_left) c, sE, wE⟩

/-- Probability form. -/
theorem Contract2.pr {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    {T : Finset S} {L : C → Finset S} {J : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)}
    {pi : ℝ} {mu : Finset C → Finset C → ℝ} (h : Contract2 w T L J D1 D2 pi mu) :
    Pr P J ≤ pi ∧ ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
      Pr P (jointEv J D1 D2 A A') ≤ mu A A' := by
  refine ⟨?_, fun A A' hd hn => ?_⟩
  · obtain ⟨E, h1, -, h3⟩ := h.1
    exact (L1_cover_bound hP hLS h1).trans h3
  · obtain ⟨E, h1, -, h3⟩ := h.2 A A' hd hn
    exact (L1_cover_bound hP hLS h1).trans h3

end Contracts

/-! ### Disjointness bookkeeping of one attempt -/

/-- The survivor's own structure: old region disjoint from the latest-step sources, which are
pairwise disjoint in the coordinate. -/
structure Surv (TA : Finset S) (SL : C → Finset S) : Prop where
  TL : ∀ c, Disjoint TA (SL c)
  LL : ∀ c c', c ≠ c' → Disjoint (SL c) (SL c')

/-- Disjointness of one attempt: survivor old region `TA`, survivor latest-step sources `SL`,
partner (whole) region `SB`, step region `St0` (everything of the step except the
fresh-dirt sources), fresh-dirt sources `Src c`. -/
structure StepDisj (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) : Prop where
  TB : Disjoint TA SB
  T0 : Disjoint TA St0
  TS : ∀ c, Disjoint TA (Src c)
  LB : ∀ c, Disjoint (SL c) SB
  L0 : ∀ c, Disjoint (SL c) St0
  LS : ∀ c c', Disjoint (SL c) (Src c')
  B0 : Disjoint SB St0
  BS : ∀ c, Disjoint SB (Src c)
  S0 : ∀ c, Disjoint St0 (Src c)
  SS : ∀ c c', c ≠ c' → Disjoint (Src c) (Src c')

/-- old region of an attempt -/
def oldR [Fintype C] (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S) : Finset S :=
  TA ∪ univ.biUnion SL ∪ SB ∪ St0

/-- all sources of an attempt -/
def attR [Fintype C] (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) : Finset S :=
  oldR TA SL SB St0 ∪ univ.biUnion Src

/-! ### Building the one-attempt data from contracts -/

section Build

variable [Fintype S]

/-- One attempt with shared sources: the partner's side is `Y = (DBo ∪ DBl) ∪ M`, covered
by splitting into the partner's whole dirt (inside `SB`) and the step dirt `M` (inside
`St0 ∪ ⋃_{c ∈ A} SL c`: it may use the survivor's latest-step sources at the same
coordinates, and nothing of this step's fresh-dirt sources). -/
noncomputable def mkSh (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M f : C → Finset (Finset S)) (piA piB qm qg : ℝ)
    (muA muB : Finset C → Finset C → ℝ) : ShData S C where
  TA := TA
  SB := SB
  SrcL := SL
  Src := Src
  U := fun A => SB ∪ (St0 ∪ A.biUnion SL)
  JA := JA
  JB := JB
  DAo := DAo
  DAl := DAl
  DB := fun c => DBo c ∪ DBl c
  Mc := M
  f := f
  EJA := pick fun E => Covered JA E ∧ (∀ G ∈ E, G ⊆ TA) ∧ weight w E ≤ piA
  EJB := pick fun E => Covered JB E ∧ (∀ G ∈ E, G ⊆ SB) ∧ weight w E ≤ piB
  EAL := jfam w TA SL JA DAo DAl muA
  EY := fun A => splitFam
    (primeFam fun A => pick fun E => Covered (momEv JB (fun c => DBo c ∪ DBl c) A) E ∧
      (∀ G ∈ E, G ⊆ SB) ∧ weight w E ≤ wholeMu muB A)
    (primeFam fun A => pick fun E => Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ qm ^ A.card) A
  Ef := fun A => pick fun E => Covered (momEv ∅ f A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧
    weight w E ≤ qg ^ A.card
  piA := piA
  piB := piB
  qg := qg
  muAL := muA
  muY := muYn (wholeMu muB) qm

theorem mkSh_valid [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA SB St0 : Finset S}
    {SL Src : C → Finset S} {JA JB : Finset (Finset S)}
    {DAo DAl DBo DBl M f : C → Finset (Finset S)} {piA piB qm qg : ℝ}
    {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA)
    (hB : Contract w SB JB (fun c => DBo c ∪ DBl c) piB (wholeMu muB))
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ qm ^ A.card)
    (hf : StepContract w Src f qg) (hs : Surv TA SL) (hd : StepDisj TA SL SB St0 Src) :
    (mkSh w TA SL SB St0 Src JA JB DAo DAl DBo DBl M f piA piB qm qg muA muB).Valid w := by
  exact
  { JA_cov := (pick_spec hA.1).1
    JA_sub := (pick_spec hA.1).2.1
    JA_wt := (pick_spec hA.1).2.2
    JB_cov := (pick_spec hB.1).1
    JB_sub := (pick_spec hB.1).2.1
    JB_wt := (pick_spec hB.1).2.2
    AL_cov := fun A A' h1 h2 => (jfam_spec hA h1 h2).1
    AL_sub := fun A A' h1 h2 => (jfam_spec hA h1 h2).2.1
    AL_wt := fun A A' h1 h2 => (jfam_spec hA h1 h2).2.2
    Y_cov := fun A _ => by
      refine splitFam_covered (X1 := momEv JB (fun c => DBo c ∪ DBl c)) (X2 := momEv ∅ M) ?_
        (prime_covered fun A h => (pick_spec (hB.2 A h)).1) (prime_covered fun A h => (pick_spec (hM A h)).1)
      intro F hF
      obtain ⟨jb, h⟩ := mem_momEv.mp hF
      have h' : ∀ c ∈ A, F ∈ DBo c ∪ DBl c ∨ F ∈ M c :=
        fun c hc => Finset.mem_union.mp (h c hc)
      obtain ⟨A', hA', h1, h2⟩ := exists_split h'
      exact ⟨A', hA', mem_momEv.mpr ⟨jb, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩
    Y_sub := fun A _ => by
      refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
      · exact (prime_subset (T := fun _ => SB) (fun A h => (pick_spec (hB.2 A h)).2.1) A' G hG).trans
          Finset.subset_union_left
      · exact ((prime_subset (T := fun A => St0 ∪ A.biUnion SL) (fun A h => (pick_spec (hM A h)).2.1)
          (A \ A') G hG).trans (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset))).trans
          Finset.subset_union_right
    Y_wt := fun A _ =>
      splitFam_weight_le hw (T1 := fun _ => SB) (T2 := fun A => St0 ∪ A.biUnion SL)
        (m1 := prime (wholeMu muB)) (m2 := fun A => qm ^ A.card)
        (prime_subset (T := fun _ => SB) fun A h => (pick_spec (hB.2 A h)).2.1)
        (prime_subset (T := fun A => St0 ∪ A.biUnion SL) fun A h => (pick_spec (hM A h)).2.1)
        (fun A' _ => Finset.disjoint_union_right.mpr
          ⟨hd.B0, disj_biUnion_of (fun c => (hd.LB c).symm) _⟩)
        (prime_weight fun A h => (pick_spec (hB.2 A h)).2.2) (prime_weight_pow fun A h => (pick_spec (hM A h)).2.2)
    f_cov := fun A h => (pick_spec (hf A h)).1
    f_sub := fun A h => (pick_spec (hf A h)).2.1
    f_wt := fun A h => (pick_spec (hf A h)).2.2
    dTU := fun A => Finset.disjoint_union_right.mpr
      ⟨hd.TB, Finset.disjoint_union_right.mpr ⟨hd.T0, disj_biUnion_of hs.TL A⟩⟩
    dUL := fun A A' h => Finset.disjoint_union_left.mpr
      ⟨disj_biUnion_of (fun c => (hd.LB c).symm) A', Finset.disjoint_union_left.mpr
        ⟨disj_biUnion_of (fun c => (hd.L0 c).symm) A', biUnion_disj_of_disj hs.LL h⟩⟩
    dUS := fun A A' _ => Finset.disjoint_union_left.mpr
      ⟨disj_biUnion_of hd.BS A', Finset.disjoint_union_left.mpr
        ⟨disj_biUnion_of hd.S0 A', biUnion_disj_all hd.LS A A'⟩⟩
    SB_U := fun _ => Finset.subset_union_left
    U_mono := fun _ _ h => Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ h))
    dTS := hd.TS
    dLS := hd.LS }

lemma mkSh_old [Fintype C] (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M f : C → Finset (Finset S)) (piA piB qm qg : ℝ)
    (muA muB : Finset C → Finset C → ℝ) :
    (mkSh w TA SL SB St0 Src JA JB DAo DAl DBo DBl M f piA piB qm qg muA muB).Old ∪ St0 ⊆
      oldR TA SL SB St0 := by
  intro x hx
  change x ∈ TA ∪ univ.biUnion SL ∪ (SB ∪ (St0 ∪ univ.biUnion SL)) ∪ St0 at hx
  unfold oldR
  simp only [Finset.mem_union] at hx ⊢
  tauto

end Build

/-! ### Retries: the delivered joint event -/

section Deliv

variable [Fintype S]

lemma deliv_unique {R : ℕ → Finset (Finset S)} {F : Finset S} {k k' : ℕ}
    (h1 : ∀ j < k, F ∈ R j) (h2 : F ∉ R k) (h1' : ∀ j < k', F ∈ R j) (h2' : F ∉ R k') :
    k' = k := by
  rcases Nat.lt_trichotomy k' k with h | h | h
  · exact absurd (h1 k' h) h2'
  · exact h
  · exact absurd (h1' k h) h2

/-- The delivered joint event is contained in the first-accept event of the per-attempt
joint events (the delivered attempt is unique). -/
lemma deliv_joint_subset {R J : ℕ → Finset (Finset S)} {D1 D2 : ℕ → C → Finset (Finset S)}
    {K : ℕ} {A A' : Finset C} (hne : (A ∪ A').Nonempty) :
    jointEv (deliv R J K) (fun c => deliv R (fun k => D1 k c) K)
        (fun c => deliv R (fun k => D2 k c) K) A A' ⊆
      firstAccept R (fun k => jointEv (J k) (D1 k) (D2 k) A A') K := by
  intro F hF
  obtain ⟨hJ, hD1, hD2⟩ := mem_jointEv.mp hF
  have hex : ∃ k < K, (∀ j < k, F ∈ R j) ∧ F ∉ R k := by
    obtain ⟨c0, hc0⟩ := hne
    rcases Finset.mem_union.mp hc0 with h | h
    · obtain ⟨k, hk, h1, h2, -⟩ := mem_deliv.mp (hD1 c0 h)
      exact ⟨k, hk, h1, h2⟩
    · obtain ⟨k, hk, h1, h2, -⟩ := mem_deliv.mp (hD2 c0 h)
      exact ⟨k, hk, h1, h2⟩
  obtain ⟨k, hk, h1, h2⟩ := hex
  refine (mem_firstAccept K).mpr ⟨k, hk, h1, mem_jointEv.mpr
    ⟨fun hj => hJ (mem_deliv.mpr ⟨k, hk, h1, h2, hj⟩), fun c hc => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨k', -, h1', h2', h3'⟩ := mem_deliv.mp (hD1 c hc)
    rw [← deliv_unique h1 h2 h1' h2']
    exact h3'
  · obtain ⟨k', -, h1', h2', h3'⟩ := mem_deliv.mp (hD2 c hc)
    rw [← deliv_unique h1 h2 h1' h2']
    exact h3'

/-- Delivery commutes with unions (same delivered attempt). -/
lemma deliv_union {R X Y : ℕ → Finset (Finset S)} {K : ℕ} :
    deliv R (fun k => X k ∪ Y k) K = deliv R X K ∪ deliv R Y K := by
  ext F
  rw [Finset.mem_union, mem_deliv, mem_deliv, mem_deliv]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩
    rcases Finset.mem_union.mp h3 with h | h
    · exact Or.inl ⟨k, hk, h1, h2, h⟩
    · exact Or.inr ⟨k, hk, h1, h2, h⟩
  · rintro (⟨k, hk, h1, h2, h⟩ | ⟨k, hk, h1, h2, h⟩)
    · exact ⟨k, hk, h1, h2, Finset.mem_union_left _ h⟩
    · exact ⟨k, hk, h1, h2, Finset.mem_union_right _ h⟩

/-- The delivered dirty set is the union of the delivered fresh (= new "last") part and the
delivered inherited (= new "old") part. -/
lemma deliv_Dout (R : ℕ → Finset (Finset S)) (ev : ℕ → CheckData S C) (K : ℕ) (c : C) :
    deliv R (fun k => (ev k).Dout c) K =
      deliv R (fun k => (ev k).f c) K ∪ deliv R (fun k => (ev k).inhD c) K :=
  deliv_union

end Deliv

/-! ### Numbers of one check (functions of the input numbers) -/

section Numbers

def muYs (muB : Finset C → Finset C → ℝ) (qm : ℝ) (A : Finset C) : ℝ := muYn (wholeMu muB) qm A

def junkS [Fintype C] (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (qm : ℝ) (wmin : ℕ) :
    ℝ :=
  piA * piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
    ∑ A2 ∈ A0.powerset, wholeMu muA A2 * prime (muYs muB qm) (A0 \ A2)

def zbS (piB : ℝ) (muB : Finset C → Finset C → ℝ) (qm : ℝ) (A : Finset C) : ℝ :=
  if A = ∅ then 1 else muYs muB qm A + piB

def inhS (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (qm : ℝ) (A1 : Finset C) : ℝ :=
  ∑ A2 ∈ A1.powerset, muA A2 (A1 \ A2) * zbS piB muB qm A2 + piA * muYs muB qm A1

def jointS (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (qm qg : ℝ) (A A' : Finset C) :
    ℝ :=
  prime (inhS piA piB muA muB qm) A * qg ^ A'.card

def rhoS [Fintype C] (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (rs : ℝ) : ℝ :=
  piA + piB + ∑ c, wholeMu muA {c} + ∑ c, wholeMu muB {c} + rs

variable {piA piB qm qg rs : ℝ} {muA muB : Finset C → Finset C → ℝ}

lemma prime2_nonneg {mu : Finset C → Finset C → ℝ} (h : ∀ A A', 0 ≤ mu A A') (A A' : Finset C) :
    0 ≤ prime2 mu A A' := by
  unfold prime2; split_ifs
  · exact zero_le_one
  · exact h A A'

lemma wholeMu_nonneg {mu : Finset C → Finset C → ℝ} (h : ∀ A A', 0 ≤ mu A A') (A : Finset C) :
    0 ≤ wholeMu mu A :=
  Finset.sum_nonneg fun _ _ => prime2_nonneg h _ _

lemma muYs_nonneg (hB : ∀ A A', 0 ≤ muB A A') (hq : 0 ≤ qm) (A : Finset C) :
    0 ≤ muYs muB qm A :=
  muYn_nonneg (wholeMu_nonneg hB) hq A

lemma junkS_nonneg [Fintype C] (wmin : ℕ) (hpA : 0 ≤ piA) (hpB : 0 ≤ piB)
    (hA : ∀ A A', 0 ≤ muA A A') (hB : ∀ A A', 0 ≤ muB A A') (hq : 0 ≤ qm) :
    0 ≤ junkS piA piB muA muB qm wmin :=
  add_nonneg (mul_nonneg hpA hpB) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (wholeMu_nonneg hA _) (prime_nonneg (muYs_nonneg hB hq) _))

lemma inhS_nonneg (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hq : 0 ≤ qm) (A1 : Finset C) :
    0 ≤ inhS piA piB muA muB qm A1 := by
  unfold inhS
  refine add_nonneg (Finset.sum_nonneg fun A2 _ => mul_nonneg (hA _ _) ?_)
    (mul_nonneg hpA (muYs_nonneg hB hq _))
  unfold zbS; split_ifs
  · exact zero_le_one
  · exact add_nonneg (muYs_nonneg hB hq _) hpB

lemma jointS_nonneg (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hq : 0 ≤ qm) (hg : 0 ≤ qg) (A A' : Finset C) :
    0 ≤ jointS piA piB muA muB qm qg A A' :=
  mul_nonneg (prime_nonneg (inhS_nonneg hpA hpB hA hB hq) _) (pow_nonneg hg _)

lemma rhoS_nonneg [Fintype C] (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hr : 0 ≤ rs) : 0 ≤ rhoS piA piB muA muB rs := by
  unfold rhoS
  have h1 : 0 ≤ ∑ c, wholeMu muA {c} := Finset.sum_nonneg fun _ _ => wholeMu_nonneg hA _
  have h2 : 0 ≤ ∑ c, wholeMu muB {c} := Finset.sum_nonneg fun _ _ => wholeMu_nonneg hB _
  linarith

end Numbers

/-! ### One check with retries, at the level of joint contracts -/

section Check

variable [Fintype S] [Fintype C]

lemma att_disj {K : ℕ} {att : ℕ → Finset S}
    (hdis : ∀ i j, i < j → j < K → Disjoint (att i) (att j)) {i j : ℕ} (hi : i < K)
    (hj : j < K) (hij : i ≠ j) : Disjoint (att i) (att j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hdis i j h hj
  · exact (hdis j i h hi).symm

/-- The delivered block of a check has the survivor structure required of the next check's
survivor: its old region is disjoint from `⋃_k Src_k c`, and these are pairwise disjoint. -/
theorem out_surv {K : ℕ} {TA SB St0 : ℕ → Finset S} {SL Src : ℕ → C → Finset S}
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (SB k) (St0 k) (Src k))
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (SB i) (St0 i) (Src i))
        (attR (TA j) (SL j) (SB j) (St0 j) (Src j))) :
    Surv ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (SB k) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c) := by
  have hO : ∀ k, oldR (TA k) (SL k) (SB k) (St0 k) ⊆ attR (TA k) (SL k) (SB k) (St0 k) (Src k) :=
    fun k => Finset.subset_union_left
  have hS : ∀ k c, Src k c ⊆ attR (TA k) (SL k) (SB k) (St0 k) (Src k) := fun k c =>
    (Finset.subset_biUnion_of_mem (Src k) (Finset.mem_univ c)).trans Finset.subset_union_right
  refine ⟨fun c => ?_, fun c c' hcc => ?_⟩
  · rw [Finset.disjoint_biUnion_left]
    intro k hk
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have hk' := Finset.mem_range.mp hk
    have hj' := Finset.mem_range.mp hj
    by_cases hkj : k = j
    · subst hkj
      have h := hd k hk'
      unfold oldR
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨h.TS c, ?_⟩, h.BS c⟩, h.S0 c⟩
      rw [Finset.disjoint_biUnion_left]
      exact fun c' _ => h.LS c' c
    · exact Finset.disjoint_of_subset_left (hO k)
        (Finset.disjoint_of_subset_right (hS j c) (att_disj hdis hk' hj' hkj))
  · rw [Finset.disjoint_biUnion_left]
    intro k hk
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have hk' := Finset.mem_range.mp hk
    have hj' := Finset.mem_range.mp hj
    by_cases hkj : k = j
    · subst hkj
      exact (hd k hk').SS c c' hcc
    · exact Finset.disjoint_of_subset_left (hS k c)
        (Finset.disjoint_of_subset_right (hS j c') (att_disj hdis hk' hj' hkj))

/-- ONE CHECK WITH SHARED SOURCES AND `K` ATTEMPTS (the induction step).

Attempt `k`: survivor with joint contract on `(TA k, SL k)`; partner with joint contract on
`(TB k, SLB k)` (used only through its whole dirt, on `SB k := TB k ∪ ⋃_c SLB k c`); step
with region `St0 k` and fresh-dirt sources `Src k c`; step dirt `M k` on the partner's side
covered inside `St0 k ∪ ⋃_{c∈A} SL k c` (shared with the survivor's latest step at the same
coordinates); fresh dirt covered inside `⋃_{c∈A} Src k c`; rejecting step events inside
`St0 k`. Failure of all `K` attempts is counted as junk (`+ ρ^K`).

Conclusion: the delivered block has the joint contract with old part = delivered inherited
dirt and last part = delivered fresh dirt, on the old region `⋃_k oldR_k` with latest-step
sources `c ↦ ⋃_k Src k c`. -/
theorem check_contract2 {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (wmin K : ℕ)
    (TA TB St0 : ℕ → Finset S) (SL SLB Src : ℕ → C → Finset S)
    (JA JB : ℕ → Finset (Finset S)) (DAo DAl DBo DBl M f : ℕ → C → Finset (Finset S))
    (R Rstep : ℕ → Finset (Finset S)) (piA piB qm qg rhoStep : ℝ)
    (muA muB : Finset C → Finset C → ℝ)
    (hA : ∀ k < K, Contract2 w (TA k) (SL k) (JA k) (DAo k) (DAl k) piA muA)
    (hB : ∀ k < K, Contract2 w (TB k) (SLB k) (JB k) (DBo k) (DBl k) piB muB)
    (hM : ∀ k < K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv ∅ (M k) A) E ∧ (∀ G ∈ E, G ⊆ St0 k ∪ A.biUnion (SL k)) ∧
      weight w E ≤ qm ^ A.card)
    (hf : ∀ k < K, StepContract w (Src k) (f k) qg)
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St0 k) ∧
      weight w E ≤ rhoStep)
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ JA k ∨ F ∈ JB k ∨ (∃ c, F ∈ DAo k c ∪ DAl k c) ∨
      (∃ c, F ∈ DBo k c ∪ DBl k c) ∨ F ∈ Rstep k)
    (hs : ∀ k < K, Surv (TA k) (SL k))
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k) (Src k))
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (TB i ∪ univ.biUnion (SLB i)) (St0 i) (Src i))
        (attR (TA j) (SL j) (TB j ∪ univ.biUnion (SLB j)) (St0 j) (Src j)))
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muA A A') (hmB : ∀ A A', 0 ≤ muB A A')
    (hqm : 0 ≤ qm) (hqg : 0 ≤ qg) (hr : 0 ≤ rhoStep)
    (hrho1 : rhoS piA piB muA muB rhoStep < 1) :
    Contract2 w
      ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
        (fun c => DBo k c ∪ DBl k c) (M k) (f k)).Jout wmin) K ∪ prefixEv R K)
      (fun c => deliv R (fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
        (fun c => DBo k c ∪ DBl k c) (M k) (f k)).inhD c) K)
      (fun c => deliv R (fun k => f k c) K)
      (junkS piA piB muA muB qm wmin / (1 - rhoS piA piB muA muB rhoStep) +
        rhoS piA piB muA muB rhoStep ^ K)
      (fun A A' => jointS piA piB muA muB qm qg A A' / (1 - rhoS piA piB muA muB rhoStep)) := by
  classical
  let SBs : ℕ → Finset S := fun k => TB k ∪ univ.biUnion (SLB k)
  let Old : ℕ → Finset S := fun k => oldR (TA k) (SL k) (SBs k) (St0 k)
  let dd : ℕ → ShData S C := fun k => mkSh w (TA k) (SL k) (SBs k) (St0 k) (Src k) (JA k) (JB k)
    (DAo k) (DAl k) (DBo k) (DBl k) (M k) (f k) piA piB qm qg muA muB
  have hBw : ∀ k < K, Contract w (SBs k) (JB k) (fun c => DBo k c ∪ DBl k c) piB (wholeMu muB) :=
    fun k hk => (hB k hk).whole hw
  have hv : ∀ k < K, (dd k).Valid w := fun k hk =>
    mkSh_valid hw (hA k hk) (hBw k hk) (hM k hk) (hf k hk) (hs k hk) (hd k hk)
  have hOld : ∀ k, (dd k).Old ∪ St0 k ⊆ Old k := fun k =>
    mkSh_old w (TA k) (SL k) (SBs k) (St0 k) (Src k) (JA k) (JB k) (DAo k) (DAl k) (DBo k)
      (DBl k) (M k) (f k) piA piB qm qg muA muB
  have hOld' : ∀ k, (dd k).Old ⊆ Old k := fun k => Finset.subset_union_left.trans (hOld k)
  -- rejection families
  let ER : ℕ → Finset (Finset S) := fun k =>
    pick fun E => Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St0 k) ∧ weight w E ≤ rhoStep
  let EB1 : ℕ → C → Finset (Finset S) := fun k c =>
    pick fun E => Covered (momEv (JB k) (fun c => DBo k c ∪ DBl k c) {c}) E ∧
      (∀ G ∈ E, G ⊆ SBs k) ∧ weight w E ≤ wholeMu muB {c}
  have hEB1 : ∀ k < K, ∀ c, Covered (momEv (JB k) (fun c => DBo k c ∪ DBl k c) {c}) (EB1 k c) ∧
      (∀ G ∈ EB1 k c, G ⊆ SBs k) ∧ weight w (EB1 k c) ≤ wholeMu muB {c} :=
    fun k hk c => pick_spec ((hBw k hk).2 {c} (Finset.singleton_nonempty c))
  let RR : ℕ → Finset (Finset S) := fun k => (dd k).ERej (EB1 k) (ER k)
  have hRc : ∀ k < K, Covered (R k) (RR k) := fun k hk =>
    reject_covered (hv k hk) (hacc k hk) (fun c => (hEB1 k hk c).1) (pick_spec (hRs k hk)).1
  have hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ Old k := fun k hk G hG =>
    ((reject_subset (hv k hk) (fun c => (hEB1 k hk c).2.1) (pick_spec (hRs k hk)).2.1) G
      hG).trans (hOld k)
  have hRw : ∀ k < K, weight w (RR k) ≤ rhoS piA piB muA muB rhoStep := fun k hk =>
    reject_weight hw (hv k hk) (fun c => (hEB1 k hk c).2.2) (pick_spec (hRs k hk)).2.2
  have hrho0 := rhoS_nonneg (rs := rhoStep) hpA hpB hmA hmB hr
  have hLS0 : LS (fun _ => (0 : ℝ)) w := by
    intro G
    simp only [Pr, Finset.sum_const_zero]
    exact wpow_nonneg hw G
  have hdisO : ∀ i j, i < j → j < K → Disjoint (Old i) (Old j) := fun i j hij hj =>
    Finset.disjoint_of_subset_left Finset.subset_union_left
      (Finset.disjoint_of_subset_right Finset.subset_union_left (hdis i j hij hj))
  -- junk of the delivered block
  have junk := M5_generic (P := fun _ => (0 : ℝ)) (fun _ => le_rfl) hLS0 hw (R := R)
    (Ev := fun k => (dd k).ev.Jout wmin) (RR := RR) (EE := fun k => (dd k).EJ wmin) (A := Old)
    (rho := rhoS piA piB muA muB rhoStep) (c := junkS piA piB muA muB qm wmin) K hRc
    (fun k hk => junk_covered (hv k hk) wmin) hRsub
    (fun k hk G hG => (junk_subset (hv k hk) wmin G hG).trans (hOld' k)) hdisO hRw
    (fun k hk => junk_weight hw (hv k hk) wmin) hrho0 hrho1
    (junkS_nonneg wmin hpA hpB hmA hmB hqm)
  -- joint (old, last) part of the delivered block
  have joint : ∀ A A' : Finset C, Disjoint A A' → _ := fun A A' hAA =>
    M5_generic (P := fun _ => (0 : ℝ)) (fun _ => le_rfl) hLS0 hw (R := R)
      (Ev := fun k => jointEv ((dd k).ev.Jout wmin) (dd k).ev.inhD (f k) A A') (RR := RR)
      (EE := fun k => (dd k).EJt A A') (A := fun k => Old k ∪ A'.biUnion (Src k))
      (rho := rhoS piA piB muA muB rhoStep) (c := jointS piA piB muA muB qm qg A A') K hRc
      (fun k hk => jointOut_covered (hv k hk) wmin A A')
      (fun k hk G hG => (hRsub k hk G hG).trans Finset.subset_union_left)
      (fun k hk G hG => ((jointOut_subset (hv k hk) A A') G hG).trans
        (Finset.union_subset_union (hOld' k) (Finset.Subset.refl _)))
      (fun i j hij hj => Finset.disjoint_of_subset_left
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
        (Finset.disjoint_of_subset_right
          (Finset.union_subset_union (Finset.Subset.refl _)
            (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
          (hdis i j hij hj)))
      hRw (fun k hk => jointOut_weight hw (hv k hk) hAA) hrho0 hrho1
      (jointS_nonneg hpA hpB hmA hmB hqm hqg A A')
  -- the contract without the failure term
  have base : Contract2 w ((Finset.range K).biUnion Old)
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => (dd k).ev.Jout wmin) K)
      (fun c => deliv R (fun k => (dd k).ev.inhD c) K)
      (fun c => deliv R (fun k => f k c) K)
      (junkS piA piB muA muB qm wmin / (1 - rhoS piA piB muA muB rhoStep))
      (fun A A' => jointS piA piB muA muB qm qg A A' / (1 - rhoS piA piB muA muB rhoStep)) := by
    refine ⟨⟨_, covered_mono (deliv_subset_firstAccept (R := R)
      (Ev := fun k => (dd k).ev.Jout wmin) (K := K)) junk.1, junk.2.1, junk.2.2.1⟩,
      fun A A' hAA hn => ⟨_, covered_mono (deliv_joint_subset (R := R)
        (J := fun k => (dd k).ev.Jout wmin) (D1 := fun k => (dd k).ev.inhD) (D2 := f)
        (K := K) hn) (joint A A' hAA).1, fun G hG => ?_, (joint A A' hAA).2.2.1⟩⟩
    intro x hx
    obtain ⟨k, hk, hx'⟩ := Finset.mem_biUnion.mp ((joint A A' hAA).2.1 G hG hx)
    rcases Finset.mem_union.mp hx' with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc,
        Finset.mem_biUnion.mpr ⟨k, hk, hxc⟩⟩)
  -- failure of all attempts, counted as junk
  have fail : ∃ E : Finset (Finset S), Covered (prefixEv R K) E ∧
      (∀ G ∈ E, G ⊆ (Finset.range K).biUnion Old) ∧
      weight w E ≤ rhoS piA piB muA muB rhoStep ^ K := by
    refine ⟨prefixFam RR K, prefix_covered K hRc, prefixFam_subset K hRsub, ?_⟩
    rw [weight_prefixFam K hRsub hdisO]
    calc ∏ j ∈ Finset.range K, weight w (RR j)
        ≤ ∏ _j ∈ Finset.range K, rhoS piA piB muA muB rhoStep :=
          Finset.prod_le_prod (fun j _ => weight_nonneg hw _)
            (fun j hj => hRw j (Finset.mem_range.mp hj))
      _ = _ := by simp
  exact base.add_junk hw fail

end Check

end Shared

#print axioms Shared.Contract2.whole
#print axioms Shared.Contract2.add_junk
#print axioms Shared.mkSh_valid
#print axioms Shared.deliv_joint_subset
#print axioms Shared.deliv_Dout
#print axioms Shared.out_surv
#print axioms Shared.check_contract2

end FTQC
