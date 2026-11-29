/-
Stage 10A: ONE CHECK with the sharing of the real outer check circuit (R3, R4, rejection),
checked sector and other sector, one attempt and retries. Parallel to `SharedG.lean`.

Notation of one attempt: survivor `(TA, SL)` (old region, latest-step sources), partner
`(TB, SLB)`, step region `St0`, fresh-dirt sources `Src c`, and NEW: column-local step
sources `St0c c ⊆ St0` (e.g. the transversal CX of column `c`, which lies in the cone of the
partner's measurement at `c` AND in the cones of the survivor's corrections at `c`).

* (R3) the partner-side step dirt `M` on `A` is covered inside
  `mRegR A = (St0 \ ⋃_{c∉A} St0c c) ∪ SL(A) ∪ SLB(A)`: it may use the survivor's AND the
  partner's latest-step sources at the same coordinates, and the step region except the
  column-local parts of the other columns. (Stage 7: inside `St0 ∪ SL(A)`.)
* (R4) the fresh dirt (either sector) on `A` is covered inside `⋃_{c∈A} freshR c` with
  `freshR c = Src c ∪ SL c ∪ SLB c ∪ St0c c`: it may use the survivor's and the partner's
  latest-step sources and the column-local step sources at the same coordinates.
  (Stage 7: inside `Src(A)`.)
* (rejection) the rejecting step events are covered anywhere inside the attempt's old region
  `oldR = TA ∪ SL(C) ∪ (TB ∪ SLB(C)) ∪ St0` (REPORT7 F2 made explicit).
The numbers are those of `check_contractG` / `other_retryG` (stage 7), unchanged.

Proof idea. The one-attempt structure `ShData` of stage 4 is instantiated with the partner's
old region `TB` as `SB`, the partner-side region `U A = (TB ∪ SLB(A)) ∪ (stepU A ∪ SL(A))`
(column-local in the partner's latest step and in the column-local step sources), and a
TRIVIAL fresh part (`f = ∅`, `Src = ∅`): the junk, inherited and rejection lemmas of
`Shared.lean` never read the fresh part. The real fresh dirt is then multiplied with the
inherited family directly; its region `freshR(A')` is disjoint from the inherited region
`Tinh A` whenever `A ∩ A' = ∅` (`disj_Tinh_freshR`), which is all the product needs. The
delivered contract keeps the stage-4 shape: everything of `freshR` except `Src` lies in the
attempt's old region, so the joint covers lie in `oldR ∪ Src(A')` and `retry_contract2`
applies unchanged.

Built on stages 1-7, all unchanged.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedG

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Regions -/

section Regions

variable [Fintype C]

/-- the step region available to the partner-side step dirt on `A`: `St0` without the
column-local parts of the columns outside `A` -/
def stepU (St0 : Finset S) (St0c : C → Finset S) (A : Finset C) : Finset S :=
  St0 \ (univ \ A).biUnion St0c

/-- (R3) region of the partner-side step dirt on `A` -/
def mRegR (St0 : Finset S) (St0c SL SLB : C → Finset S) (A : Finset C) : Finset S :=
  stepU St0 St0c A ∪ A.biUnion SL ∪ A.biUnion SLB

/-- (R4) region of the fresh dirt at column `c` -/
def freshR (Src SL SLB St0c : C → Finset S) (c : C) : Finset S :=
  Src c ∪ SL c ∪ SLB c ∪ St0c c

lemma stepU_sub {St0 : Finset S} {St0c : C → Finset S} {A : Finset C} :
    stepU St0 St0c A ⊆ St0 := Finset.sdiff_subset

lemma stepU_mono {St0 : Finset S} {St0c : C → Finset S} {A A' : Finset C} (h : A ⊆ A') :
    stepU St0 St0c A ⊆ stepU St0 St0c A' := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨h1, fun h3 => h2 ?_⟩
  obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp h3
  obtain ⟨-, hc'⟩ := Finset.mem_sdiff.mp hc
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h4 => hc' (h h4)⟩,
    hxc⟩

lemma stepU_disj {St0 : Finset S} {St0c : C → Finset S} {A : Finset C} {c : C} (hc : c ∉ A) :
    Disjoint (stepU St0 St0c A) (St0c c) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (Finset.mem_sdiff.mp hx).2
    (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩, hx'⟩)

lemma mRegR_mono {St0 : Finset S} {St0c SL SLB : C → Finset S} {A A' : Finset C}
    (h : A ⊆ A') : mRegR St0 St0c SL SLB A ⊆ mRegR St0 St0c SL SLB A' :=
  Finset.union_subset_union (Finset.union_subset_union (stepU_mono h)
    (Finset.biUnion_subset_biUnion_of_subset_left _ h))
    (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- Stage 7's `M` region is inside the R3 region. -/
lemma mReg_sub_mRegR {St0 : Finset S} {SL SLB : C → Finset S} (A : Finset C) :
    St0 ∪ A.biUnion SL ⊆ mRegR St0 (fun _ => ∅) SL SLB A := by
  intro x hx
  unfold mRegR stepU
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, by simp⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

/-- Stage 7's fresh region is inside the R4 region. -/
lemma src_sub_freshR {Src SL SLB St0c : C → Finset S} (c : C) :
    Src c ⊆ freshR Src SL SLB St0c c :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)

end Regions

/-! ### One attempt -/

section Build

variable [Fintype S] [Fintype C]

/-- The partner-side region of one attempt. -/
def uR (TB : Finset S) (SLB : C → Finset S) (St0 : Finset S) (St0c SL : C → Finset S)
    (A : Finset C) : Finset S :=
  (TB ∪ A.biUnion SLB) ∪ (stepU St0 St0c A ∪ A.biUnion SL)

/-- One attempt with the R3 partner side and a TRIVIAL fresh part (the fresh dirt is handled
separately, `jointR_*`). -/
noncomputable def mkShR (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (TB : Finset S)
    (SLB : C → Finset S) (St0 : Finset S) (St0c : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M : C → Finset (Finset S)) (piA piB : ℝ) (gm : Finset C → ℝ)
    (muA muB : Finset C → Finset C → ℝ) : ShData S C where
  TA := TA
  SB := TB
  SrcL := SL
  Src := fun _ => ∅
  U := uR TB SLB St0 St0c SL
  JA := JA
  JB := JB
  DAo := DAo
  DAl := DAl
  DB := fun c => DBo c ∪ DBl c
  Mc := M
  f := fun _ => ∅
  EJA := pick fun E => Covered JA E ∧ (∀ G ∈ E, G ⊆ TA) ∧ weight w E ≤ piA
  EJB := pick fun E => Covered JB E ∧ (∀ G ∈ E, G ⊆ TB) ∧ weight w E ≤ piB
  EAL := jfam w TA SL JA DAo DAl muA
  EY := fun A => splitFam (primeFam (wholeFam (jfam w TB SLB JB DBo DBl muB)))
    (primeFam fun A => pick fun E => Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ mRegR St0 St0c SL SLB A) ∧ weight w E ≤ gm A) A
  Ef := fun _ => ∅
  piA := piA
  piB := piB
  qg := 0
  muAL := muA
  muY := muYG (wholeMu muB) gm

variable {w : S → ℝ} {TA TB St0 : Finset S} {SL SLB Src St0c : C → Finset S}

lemma dTU_R (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    (A : Finset C) : Disjoint TA (uR TB SLB St0 St0c SL A) := by
  unfold uR
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right ?_ hd.TB,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_right stepU_sub hd.T0,
      disj_biUnion_of hs.TL A⟩⟩
  exact Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))

lemma SLB_sub (c : C) : SLB c ⊆ TB ∪ univ.biUnion SLB :=
  (Finset.subset_biUnion_of_mem SLB (Finset.mem_univ c)).trans Finset.subset_union_right

lemma TB_sub : TB ⊆ TB ∪ univ.biUnion SLB := Finset.subset_union_left

lemma dUL_R (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    {A A' : Finset C} (h : Disjoint A A') :
    Disjoint (uR TB SLB St0 St0c SL A) (A'.biUnion SL) := by
  unfold uR
  rw [Finset.disjoint_biUnion_right]
  intro c' hc'
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_of_subset_left TB_sub (hd.LB c').symm, ?_⟩,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left stepU_sub (hd.L0 c').symm, ?_⟩⟩
  · rw [Finset.disjoint_biUnion_left]
    exact fun c _ => Finset.disjoint_of_subset_left (SLB_sub c) (hd.LB c').symm
  · rw [Finset.disjoint_biUnion_left]
    intro c hc
    exact hs.LL c c' (fun e => Finset.disjoint_left.mp h hc (e ▸ hc'))

lemma uR_mono {A A' : Finset C} (h : A ⊆ A') :
    uR TB SLB St0 St0c SL A ⊆ uR TB SLB St0 St0c SL A' :=
  Finset.union_subset_union
    (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ h))
    (Finset.union_subset_union (stepU_mono h) (Finset.biUnion_subset_biUnion_of_subset_left _ h))

lemma mRegR_sub_uR {A A' : Finset C} (h : A' ⊆ A) :
    mRegR St0 St0c SL SLB A' ⊆ uR TB SLB St0 St0c SL A := by
  intro x hx
  unfold mRegR at hx
  unfold uR
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (stepU_mono h hx))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.biUnion_subset_biUnion_of_subset_left _ h hx))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.biUnion_subset_biUnion_of_subset_left _ h hx))

/-- disjointness of the two factors of the R3 partner side -/
lemma disj_B_M (hsB : Surv TB SLB) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    {A2 A3 : Finset C} (h : Disjoint A2 A3) :
    Disjoint (TB ∪ A2.biUnion SLB) (mRegR St0 St0c SL SLB A3) := by
  unfold mRegR
  have hB0 : ∀ X ⊆ TB ∪ univ.biUnion SLB, Disjoint X (stepU St0 St0c A3) := fun X hX =>
    Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right stepU_sub hd.B0)
  have hBL : ∀ X ⊆ TB ∪ univ.biUnion SLB, Disjoint X (A3.biUnion SL) := fun X hX =>
    Finset.disjoint_of_subset_left hX (disj_biUnion_of (fun c => (hd.LB c).symm) A3)
  have hA2 : A2.biUnion SLB ⊆ TB ∪ univ.biUnion SLB :=
    Finset.biUnion_subset.mpr fun c _ => SLB_sub c
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hB0 _ TB_sub, hBL _ TB_sub⟩,
      disj_biUnion_of hsB.TL A3⟩,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨hB0 _ hA2, hBL _ hA2⟩, biUnion_disj_of_disj hsB.LL h⟩⟩

theorem mkShR_valid (hw : ∀ s, 0 ≤ w s) {JA JB : Finset (Finset S)}
    {DAo DAl DBo DBl M : C → Finset (Finset S)} {piA piB : ℝ} {gm : Finset C → ℝ}
    {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA) (hB : Contract2 w TB SLB JB DBo DBl piB muB)
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ mRegR St0 St0c SL SLB A) ∧ weight w E ≤ gm A)
    (hs : Surv TA SL) (hsB : Surv TB SLB)
    (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) :
    (mkShR w TA SL TB SLB St0 St0c JA JB DAo DAl DBo DBl M piA piB gm muA muB).Valid w := by
  have hBc : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv JB DBo DBl A A') (jfam w TB SLB JB DBo DBl muB A A') :=
    fun _ _ hd hn => (jfam_spec hB hd hn).1
  have hBs : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ jfam w TB SLB JB DBo DBl muB A A', G ⊆ TB ∪ A'.biUnion SLB :=
    fun _ _ hd hn => (jfam_spec hB hd hn).2.1
  have hBw : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      weight w (jfam w TB SLB JB DBo DBl muB A A') ≤ muB A A' :=
    fun _ _ hd hn => (jfam_spec hB hd hn).2.2
  have hWs : ∀ A, A.Nonempty → ∀ G ∈ wholeFam (jfam w TB SLB JB DBo DBl muB) A,
      G ⊆ TB ∪ A.biUnion SLB := fun A _ => wholeFam_subset hBs A
  have hMs : ∀ A, A.Nonempty → ∀ G ∈ (pick fun E => Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ mRegR St0 St0c SL SLB A) ∧ weight w E ≤ gm A), G ⊆
      mRegR St0 St0c SL SLB A := fun A h => (pick_spec (hM A h)).2.1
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
        (prime_covered fun A _ => wholeFam_covered hBc A)
        (prime_covered fun A h => (pick_spec (hM A h)).1)
      intro F hF
      obtain ⟨jb, h⟩ := mem_momEv.mp hF
      have h' : ∀ c ∈ A, F ∈ DBo c ∪ DBl c ∨ F ∈ M c :=
        fun c hc => Finset.mem_union.mp (h c hc)
      obtain ⟨A', hA', h1, h2⟩ := exists_split h'
      exact ⟨A', hA', mem_momEv.mpr ⟨jb, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩
    Y_sub := fun A _ => by
      refine splitFam_subset (fun A' hA' G hG => ?_) (fun A' _ G hG => ?_)
      · refine (prime_subset (T := fun A => TB ∪ A.biUnion SLB) hWs A' G hG).trans ?_
        exact (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.mp hA'))).trans
          Finset.subset_union_left
      · exact (prime_subset (T := fun A => mRegR St0 St0c SL SLB A) hMs (A \ A') G hG).trans
          (mRegR_sub_uR Finset.sdiff_subset)
    Y_wt := fun A _ =>
      splitFam_weight_le hw (T1 := fun A => TB ∪ A.biUnion SLB)
        (T2 := fun A => mRegR St0 St0c SL SLB A)
        (m1 := prime (wholeMu muB)) (m2 := prime gm)
        (prime_subset (T := fun A => TB ∪ A.biUnion SLB) hWs)
        (prime_subset (T := fun A => mRegR St0 St0c SL SLB A) hMs)
        (fun A' _ => disj_B_M hsB hd Finset.disjoint_sdiff)
        (prime_weight fun A _ => wholeFam_weight hw hBw A)
        (prime_weight fun A h => (pick_spec (hM A h)).2.2)
    f_cov := fun A hA F hF => by
      obtain ⟨c, hc⟩ := hA
      have h := (mem_momEv.mp hF).2 c hc
      simp [mkShR] at h
    f_sub := fun A _ G hG => by simp [mkShR] at hG
    f_wt := fun A _ => by
      show weight w (∅ : Finset (Finset S)) ≤ (0 : ℝ) ^ A.card
      rw [show weight w (∅ : Finset (Finset S)) = 0 by simp [weight]]
      exact pow_nonneg le_rfl _
    dTU := dTU_R hs hd
    dUL := fun A A' h => dUL_R hs hd h
    dUS := fun A A' _ => by
      show Disjoint _ (A'.biUnion fun _ => (∅ : Finset S))
      rw [Finset.disjoint_biUnion_right]; exact fun _ _ => Finset.disjoint_empty_right _
    SB_U := fun _ => Finset.subset_union_left.trans Finset.subset_union_left
    U_mono := fun _ _ h => uR_mono h
    dTS := fun _ => by simp [mkShR]
    dLS := fun _ _ => by simp [mkShR] }

lemma mkShR_Old_sub (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (TB : Finset S)
    (SLB : C → Finset S) (St0 : Finset S) (St0c : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M : C → Finset (Finset S)) (piA piB : ℝ) (gm : Finset C → ℝ)
    (muA muB : Finset C → Finset C → ℝ) :
    (mkShR w TA SL TB SLB St0 St0c JA JB DAo DAl DBo DBl M piA piB gm muA muB).Old ⊆
      oldR TA SL (TB ∪ univ.biUnion SLB) St0 := by
  intro x hx
  change x ∈ TA ∪ univ.biUnion SL ∪ ((TB ∪ univ.biUnion SLB) ∪
    (stepU St0 St0c univ ∪ univ.biUnion SL)) at hx
  unfold oldR
  have h0 : x ∈ stepU St0 St0c univ → x ∈ St0 := fun h => stepU_sub h
  simp only [Finset.mem_union] at hx ⊢
  tauto

/-! #### Disjointness of the inherited region and the R4 fresh region -/

lemma disj_TA_fR (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    (hc : ∀ c, St0c c ⊆ St0) (c' : C) : Disjoint TA (freshR Src SL SLB St0c c') :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hd.TS c', hs.TL c'⟩,
      Finset.disjoint_of_subset_right (SLB_sub c') hd.TB⟩,
    Finset.disjoint_of_subset_right (hc c') hd.T0⟩

lemma disj_SL_fR (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    (hc : ∀ c, St0c c ⊆ St0) {c c' : C} (hcc : c ≠ c') :
    Disjoint (SL c) (freshR Src SL SLB St0c c') :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hd.LS c c', hs.LL c c' hcc⟩,
      Finset.disjoint_of_subset_right (SLB_sub c') (hd.LB c)⟩,
    Finset.disjoint_of_subset_right (hc c') (hd.L0 c)⟩

lemma disj_B_fR (hsB : Surv TB SLB) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    (hc : ∀ c, St0c c ⊆ St0) (c' : C) : Disjoint TB (freshR Src SL SLB St0c c') :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left TB_sub (hd.BS c'),
      Finset.disjoint_of_subset_left TB_sub (hd.LB c').symm⟩, hsB.TL c'⟩,
    Finset.disjoint_of_subset_left TB_sub (Finset.disjoint_of_subset_right (hc c') hd.B0)⟩

lemma disj_SLB_fR (hsB : Surv TB SLB) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    (hc : ∀ c, St0c c ⊆ St0) {c c' : C} (hcc : c ≠ c') :
    Disjoint (SLB c) (freshR Src SL SLB St0c c') :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left (SLB_sub c) (hd.BS c'),
      Finset.disjoint_of_subset_left (SLB_sub c) (hd.LB c').symm⟩, hsB.LL c c' hcc⟩,
    Finset.disjoint_of_subset_left (SLB_sub c) (Finset.disjoint_of_subset_right (hc c') hd.B0)⟩

lemma disj_U_fR (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src)
    {A : Finset C} {c' : C} (hc' : c' ∉ A) :
    Disjoint (stepU St0 St0c A) (freshR Src SL SLB St0c c') :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left stepU_sub (hd.S0 c'),
      Finset.disjoint_of_subset_left stepU_sub (hd.L0 c').symm⟩,
      Finset.disjoint_of_subset_left stepU_sub
        (Finset.disjoint_of_subset_right (SLB_sub c') hd.B0.symm)⟩,
    stepU_disj hc'⟩

/-- The inherited region on `A` avoids the R4 fresh region on every `A'` disjoint from `A`. -/
lemma disj_Tinh_freshR (hs : Surv TA SL) (hsB : Surv TB SLB)
    (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) (hc : ∀ c, St0c c ⊆ St0)
    {A A' : Finset C} (h : Disjoint A A') :
    Disjoint (TA ∪ A.biUnion SL ∪ uR TB SLB St0 St0c SL A)
      (A'.biUnion (freshR Src SL SLB St0c)) := by
  rw [Finset.disjoint_biUnion_right]
  intro c' hc'
  have hcA : c' ∉ A := fun h' => Finset.disjoint_left.mp h h' hc'
  have hne : ∀ c ∈ A, c ≠ c' := fun c hc e => hcA (e ▸ hc)
  have hSL : Disjoint (A.biUnion SL) (freshR Src SL SLB St0c c') := by
    rw [Finset.disjoint_biUnion_left]; exact fun c hc0 => disj_SL_fR hs hd hc (hne c hc0)
  unfold uR
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨disj_TA_fR hs hd hc c', hSL⟩, Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨disj_B_fR hsB hd hc c', ?_⟩,
      Finset.disjoint_union_left.mpr ⟨disj_U_fR hd hcA, hSL⟩⟩⟩
  rw [Finset.disjoint_biUnion_left]; exact fun c hc0 => disj_SLB_fR hsB hd hc (hne c hc0)

lemma freshR_sub_old (hc : ∀ c, St0c c ⊆ St0) (A' : Finset C) :
    A'.biUnion (freshR Src SL SLB St0c) ⊆
      oldR TA SL (TB ∪ univ.biUnion SLB) St0 ∪ A'.biUnion Src := by
  intro x hx
  obtain ⟨c, hcA, hx⟩ := Finset.mem_biUnion.mp hx
  unfold freshR at hx
  unfold oldR
  simp only [Finset.mem_union] at hx
  rcases hx with ((h | h) | h) | h
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hcA, h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (SLB_sub c h)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hc c h))

end Build

/-! ### The joint output of one attempt with the R4 fresh dirt -/

section Joint

variable [Fintype S] [Fintype C] {w : S → ℝ} {TA TB St0 : Finset S}
  {SL SLB Src St0c : C → Finset S} {JA JB : Finset (Finset S)}
  {DAo DAl DBo DBl M f : C → Finset (Finset S)} {piA piB : ℝ} {gm gf : Finset C → ℝ}
  {muA muB : Finset C → Finset C → ℝ}

/-- the delivered (inherited, fresh) family of one attempt -/
noncomputable def EJtR (d : ShData S C) (Ef : Finset C → Finset (Finset S)) (A A' : Finset C) :
    Finset (Finset S) :=
  pairFam (primeFam d.inhFam A) (primeFam Ef A')

theorem jointR_covered {d : ShData S C} (hv : d.Valid w) {Ef : Finset C → Finset (Finset S)}
    (hf : ∀ A, A.Nonempty → Covered (momEv ∅ f A) (Ef A)) (wmin : ℕ) (A A' : Finset C) :
    Covered (jointEv (d.ev.Jout wmin) d.ev.inhD f A A') (EJtR d Ef A A') := by
  intro F hF
  obtain ⟨-, h1, h2⟩ := mem_jointEv.mp hF
  exact cover_inter (prime_covered (X := momEv ∅ d.ev.inhD) (fun _ h => inh_covered hv h) A)
    (prime_covered hf A') F
    (Finset.mem_inter.mpr ⟨mem_momEv.mpr ⟨by simp, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩)

end Joint

/-! ### One check with retries, checked sector -/

section Check

variable [Fintype S] [Fintype C]

/-- The rejection cover of one attempt, with the rejecting step events anywhere in the old
region of the attempt. -/
lemma rejR_sub {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA TB St0 : Finset S}
    {SL SLB Src St0c : C → Finset S}
    {JA JB R Rstep : Finset (Finset S)} {DAo DAl DBo DBl M : C → Finset (Finset S)}
    {piA piB rhoStep : ℝ} {gm : Finset C → ℝ} {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA) (hB : Contract2 w TB SLB JB DBo DBl piB muB)
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ mRegR St0 St0c SL SLB A) ∧ weight w E ≤ gm A)
    (hRs : ∃ E : Finset (Finset S), Covered Rstep E ∧
      (∀ G ∈ E, G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0) ∧ weight w E ≤ rhoStep)
    (hacc : ∀ F ∈ R, F ∈ JA ∨ F ∈ JB ∨ (∃ c, F ∈ DAo c ∪ DAl c) ∨
      (∃ c, F ∈ DBo c ∪ DBl c) ∨ F ∈ Rstep)
    (hs : Surv TA SL) (hsB : Surv TB SLB)
    (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) :
    ∃ RR : Finset (Finset S), Covered R RR ∧
      (∀ G ∈ RR, G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0) ∧
      weight w RR ≤ rhoS piA piB muA muB rhoStep := by
  classical
  set d := mkShR w TA SL TB SLB St0 St0c JA JB DAo DAl DBo DBl M piA piB gm muA muB with hdd
  have hv : d.Valid w := mkShR_valid hw hA hB hM hs hsB hd
  have hOld := mkShR_Old_sub w TA SL TB SLB St0 St0c JA JB DAo DAl DBo DBl M piA piB gm muA muB
  obtain ⟨ER, cER, sER, wER⟩ := hRs
  have hBw := hB.whole hw
  have hEB1 : ∀ c : C, ∃ E : Finset (Finset S),
      Covered (momEv JB (fun c => DBo c ∪ DBl c) {c}) E ∧
      (∀ G ∈ E, G ⊆ TB ∪ univ.biUnion SLB) ∧ weight w E ≤ wholeMu muB {c} :=
    fun c => hBw.2 {c} (Finset.singleton_nonempty c)
  choose EB1 cEB1 sEB1 wEB1 using hEB1
  refine ⟨d.ERej EB1 ER, Shared.reject_covered hv hacc cEB1 cER, fun G hG => ?_,
    Shared.reject_weight hw hv wEB1 wER⟩
  have hSB : d.SB ⊆ d.Old := (hv.SB_U univ).trans Finset.subset_union_right
  have hTL : ∀ c, d.TA ∪ ({c} : Finset C).biUnion d.SrcL ⊆ d.Old := fun c => by
    unfold ShData.Old
    exact (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))).trans
      Finset.subset_union_left
  have hTA : d.TA ⊆ d.Old := Finset.subset_union_left.trans Finset.subset_union_left
  unfold ShData.ERej at hG
  rcases Finset.mem_union.mp hG with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (hv.JA_sub G h).trans (hTA.trans hOld)
        · exact (hv.JB_sub G h).trans (hSB.trans hOld)
      · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
        exact (wholeFam_subset hv.AL_sub {c} G hc).trans ((hTL c).trans hOld)
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
      refine (sEB1 c G hc).trans fun x hx => ?_
      unfold oldR
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  · exact sER G h

/-- **R3 + R4 + rejection: ONE CHECK WITH THE SHARING OF THE REAL OUTER CHECK, `K` attempts.**
Hypotheses as `check_contractG`, except: the partner has a joint contract on `(TB k, SLB k)`
with `Surv (TB k) (SLB k)` (used locally); the partner-side step dirt is covered inside
`mRegR (St0 k) (St0c k) (SL k) (SLB k) A` (R3); the fresh dirt is covered inside
`A.biUnion (freshR (Src k) (SL k) (SLB k) (St0c k))` (R4) with `St0c k c ⊆ St0 k`; the
rejecting step events are covered anywhere in `oldR` of the attempt. Conclusion and numbers:
exactly those of `check_contractG`. -/
theorem check_contractR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (wmin K : ℕ)
    (TA TB St0 : ℕ → Finset S) (SL SLB Src St0c : ℕ → C → Finset S)
    (JA JB : ℕ → Finset (Finset S)) (DAo DAl DBo DBl M f : ℕ → C → Finset (Finset S))
    (R Rstep : ℕ → Finset (Finset S)) (piA piB rhoStep : ℝ) (gm gf : Finset C → ℝ)
    (muA muB : Finset C → Finset C → ℝ)
    (hA : ∀ k < K, Contract2 w (TA k) (SL k) (JA k) (DAo k) (DAl k) piA muA)
    (hB : ∀ k < K, Contract2 w (TB k) (SLB k) (JB k) (DBo k) (DBl k) piB muB)
    (hc : ∀ k < K, ∀ c, St0c k c ⊆ St0 k)
    (hM : ∀ k < K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv ∅ (M k) A) E ∧ (∀ G ∈ E, G ⊆ mRegR (St0 k) (St0c k) (SL k) (SLB k) A) ∧
      weight w E ≤ gm A)
    (hf : ∀ k < K, StepContractG w (freshR (Src k) (SL k) (SLB k) (St0c k)) (f k) gf)
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧
      (∀ G ∈ E, G ⊆ oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k)) ∧
      weight w E ≤ rhoStep)
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ JA k ∨ F ∈ JB k ∨ (∃ c, F ∈ DAo k c ∪ DAl k c) ∨
      (∃ c, F ∈ DBo k c ∪ DBl k c) ∨ F ∈ Rstep k)
    (hs : ∀ k < K, Surv (TA k) (SL k)) (hsB : ∀ k < K, Surv (TB k) (SLB k))
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k) (Src k))
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (TB i ∪ univ.biUnion (SLB i)) (St0 i) (Src i))
        (attR (TA j) (SL j) (TB j ∪ univ.biUnion (SLB j)) (St0 j) (Src j)))
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muA A A') (hmB : ∀ A A', 0 ≤ muB A A')
    (hgm : ∀ A, 0 ≤ gm A) (hgf : ∀ A, 0 ≤ gf A) (hr : 0 ≤ rhoStep)
    (hrho1 : rhoS piA piB muA muB rhoStep < 1) :
    Contract2 w
      ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
        (fun c => DBo k c ∪ DBl k c) (M k) (f k)).Jout wmin) K ∪ prefixEv R K)
      (fun c => deliv R (fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
        (fun c => DBo k c ∪ DBl k c) (M k) (f k)).inhD c) K)
      (fun c => deliv R (fun k => f k c) K)
      (junkG piA piB muA muB gm wmin / (1 - rhoS piA piB muA muB rhoStep) +
        rhoS piA piB muA muB rhoStep ^ K)
      (fun A A' => jointG piA piB muA muB gm gf A A' / (1 - rhoS piA piB muA muB rhoStep)) := by
  classical
  let Old : ℕ → Finset S := fun k => oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k)
  let dd : ℕ → ShData S C := fun k => mkShR w (TA k) (SL k) (TB k) (SLB k) (St0 k) (St0c k)
    (JA k) (JB k) (DAo k) (DAl k) (DBo k) (DBl k) (M k) piA piB gm muA muB
  have hv : ∀ k < K, (dd k).Valid w := fun k hk =>
    mkShR_valid hw (hA k hk) (hB k hk) (hM k hk) (hs k hk) (hsB k hk) (hd k hk)
  have hOld' : ∀ k, (dd k).Old ⊆ Old k := fun k =>
    mkShR_Old_sub w (TA k) (SL k) (TB k) (SLB k) (St0 k) (St0c k) (JA k) (JB k) (DAo k)
      (DAl k) (DBo k) (DBl k) (M k) piA piB gm muA muB
  have hrej : ∀ k < K, ∃ RR : Finset (Finset S), Covered (R k) RR ∧
      (∀ G ∈ RR, G ⊆ Old k) ∧ weight w RR ≤ rhoS piA piB muA muB rhoStep := fun k hk =>
    rejR_sub (gm := gm) (St0c := St0c k) hw (hA k hk) (hB k hk) (hM k hk) (hRs k hk)
      (hacc k hk) (hs k hk) (hsB k hk) (hd k hk)
  choose! RR hRc hRsub hRw using hrej
  have hEf : ∀ k < K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv ∅ (f k) A) E ∧
      (∀ G ∈ E, G ⊆ A.biUnion (freshR (Src k) (SL k) (SLB k) (St0c k))) ∧ weight w E ≤ gf A :=
    fun k hk => hf k hk
  choose! Ef cEf sEf wEf using hEf
  have hrho0 := rhoS_nonneg (rs := rhoStep) hpA hpB hmA hmB hr
  -- the junk and inherited events of `dd k` do not read its (trivial) fresh part, so they are
  -- definitionally those of the real attempt (`evData ... (f k)`)
  refine retry_contract2 hw K (R := R) (RR := RR)
    (J := fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
      (fun c => DBo k c ∪ DBl k c) (M k) (f k)).Jout wmin)
    (EJ := fun k => (dd k).EJ wmin) (Old := Old) (Src := Src)
    (D1 := fun k => (evData (JA k) (JB k) (fun c => DAo k c ∪ DAl k c)
      (fun c => DBo k c ∪ DBl k c) (M k) (f k)).inhD) (D2 := f)
    (ED := fun k => EJtR (dd k) (Ef k))
    (rho := rhoS piA piB muA muB rhoStep) (cJ := junkG piA piB muA muB gm wmin)
    (cD := jointG piA piB muA muB gm gf)
    hRc hRsub hRw
    (fun k hk => junk_covered (hv k hk) wmin)
    (fun k hk G hG => (junk_subset (hv k hk) wmin G hG).trans (hOld' k))
    (fun k hk => junk_weight hw (hv k hk) wmin)
    (fun k hk A A' _ _ => jointR_covered (hv k hk) (cEf k hk) wmin A A')
    (fun k hk A A' _ _ G hG => ?_)
    (fun k hk A A' hAA _ => ?_)
    hdis hrho0 hrho1 (junkG_nonneg wmin hpA hpB hmA hmB hgm)
    (jointG_nonneg hpA hpB hmA hmB hgm hgf)
  · -- the joint cover lies in the old region and this step's fresh sources
    obtain ⟨G1, h1, G2, h2, rfl⟩ := mem_pairFam.mp hG
    refine Finset.union_subset ?_ ?_
    · exact ((prime_subset (T := (dd k).Tinh) (fun _ h => inh_subset (hv k hk) h) A G1 h1).trans
        ((hv k hk).Tinh_sub_Old A)).trans ((hOld' k).trans Finset.subset_union_left)
    · exact (prime_subset (sEf k hk) A' G2 h2).trans
        (freshR_sub_old (TA := TA k) (TB := TB k) (hc k hk) A')
  · -- the joint weight: the inherited region and the R4 region are disjoint
    exact weight_pairFam_le hw (prime_subset (T := (dd k).Tinh) (fun _ h => inh_subset (hv k hk) h) A)
      (prime_subset (sEf k hk) A')
      (disj_Tinh_freshR (hs k hk) (hsB k hk) (hd k hk) (hc k hk) hAA)
      (prime_weight (fun _ h => inh_weight hw (hv k hk) h) A) (prime_weight (wEf k hk) A')

end Check

/-! ### The other sector with R4 -/

section Other

variable [Fintype S] [Fintype C]

/-- Other sector, one attempt, with the partner used LOCALLY (joint families on `(TB, SLB)`)
and the fresh dirt in the R4 region. -/
theorem other_attemptR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA TB St0 : Finset S}
    {SL SLB Src St0c : C → Finset S} {JA JB : Finset (Finset S)}
    {DAo DAl DBo DBl f : C → Finset (Finset S)}
    {EJA EJB : Finset (Finset S)} {EAL EBL : Finset C → Finset C → Finset (Finset S)}
    {Ef : Finset C → Finset (Finset S)} {piA piB : ℝ} {gf : Finset C → ℝ}
    {muAL muBL : Finset C → Finset C → ℝ}
    (hJA : Covered JA EJA) (sJA : ∀ G ∈ EJA, G ⊆ TA) (wJA : weight w EJA ≤ piA)
    (hJB : Covered JB EJB) (sJB : ∀ G ∈ EJB, G ⊆ TB) (wJB : weight w EJB ≤ piB)
    (hAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv JA DAo DAl A A') (EAL A A'))
    (sAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → ∀ G ∈ EAL A A', G ⊆ TA ∪ A'.biUnion SL)
    (wAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (EAL A A') ≤ muAL A A')
    (hBL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv JB DBo DBl A A') (EBL A A'))
    (sBL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → ∀ G ∈ EBL A A', G ⊆ TB ∪ A'.biUnion SLB)
    (wBL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (EBL A A') ≤ muBL A A')
    (hf : ∀ A, A.Nonempty → Covered (momEv ∅ f A) (Ef A))
    (sf : ∀ A, A.Nonempty → ∀ G ∈ Ef A, G ⊆ A.biUnion (freshR Src SL SLB St0c))
    (wf : ∀ A, A.Nonempty → weight w (Ef A) ≤ gf A)
    (hs : Surv TA SL) (hsB : Surv TB SLB)
    (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) (hc : ∀ c, St0c c ⊆ St0) :
    (Covered (JA ∪ JB) (EJA ∪ EJB) ∧
      (∀ G ∈ EJA ∪ EJB, G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0) ∧
      weight w (EJA ∪ EJB) ≤ piA + piB) ∧
    ∀ A A' : Finset C, Disjoint A A' →
      Covered (jointEv (JA ∪ JB) (fun c => (DAo c ∪ DAl c) ∪ (DBo c ∪ DBl c)) f A A')
        (pairFam (splitFam (wholeFam EAL) (primeFam (wholeFam EBL)) A) (primeFam Ef A')) ∧
      (∀ G ∈ pairFam (splitFam (wholeFam EAL) (primeFam (wholeFam EBL)) A) (primeFam Ef A'),
        G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0 ∪ A'.biUnion Src) ∧
      weight w (pairFam (splitFam (wholeFam EAL) (primeFam (wholeFam EBL)) A)
        (primeFam Ef A')) ≤
        (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime (wholeMu muBL) (A \ A2)) * prime gf A' := by
  -- the region of the old part on `A`
  have hsplit : ∀ A : Finset C, ∀ G ∈ splitFam (wholeFam EAL) (primeFam (wholeFam EBL)) A,
      G ⊆ (TA ∪ A.biUnion SL) ∪ (TB ∪ A.biUnion SLB) := fun A =>
    splitFam_subset
      (fun A2 hA2 G hG => ((wholeFam_subset sAL A2 G hG).trans
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.mem_powerset.mp hA2)))).trans
        Finset.subset_union_left)
      (fun A2 _ G hG => (prime_subset (T := fun A => TB ∪ A.biUnion SLB)
        (fun A _ => wholeFam_subset sBL A) (A \ A2) G hG).trans
        ((Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)).trans
          Finset.subset_union_right))
  have hold : ∀ A : Finset C, (TA ∪ A.biUnion SL) ∪ (TB ∪ A.biUnion SLB) ⊆
      oldR TA SL (TB ∪ univ.biUnion SLB) St0 := fun A => by
    have hT : TA ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0 := fun x hx => by
      unfold oldR
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hL : univ.biUnion SL ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0 := fun x hx => by
      unfold oldR
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hB : TB ∪ univ.biUnion SLB ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0 := fun x hx => by
      unfold oldR
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    refine Finset.union_subset (Finset.union_subset hT ?_) (Finset.union_subset (TB_sub.trans hB) ?_)
    · exact (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)).trans hL
    · exact (Finset.biUnion_subset.mpr fun c _ => SLB_sub c).trans hB
  have hdisj : ∀ A A' : Finset C, Disjoint A A' →
      Disjoint ((TA ∪ A.biUnion SL) ∪ (TB ∪ A.biUnion SLB))
        (A'.biUnion (freshR Src SL SLB St0c)) := by
    intro A A' h
    rw [Finset.disjoint_biUnion_right]
    intro c' hc'
    have hne : ∀ c ∈ A, c ≠ c' := fun c hc e => Finset.disjoint_left.mp h hc (e ▸ hc')
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disj_TA_fR hs hd hc c', ?_⟩, Finset.disjoint_union_left.mpr
      ⟨disj_B_fR hsB hd hc c', ?_⟩⟩
    · rw [Finset.disjoint_biUnion_left]; exact fun c hc0 => disj_SL_fR hs hd hc (hne c hc0)
    · rw [Finset.disjoint_biUnion_left]; exact fun c hc0 => disj_SLB_fR hsB hd hc (hne c hc0)
  have hTLB : ∀ A2 A3 : Finset C, Disjoint A2 A3 →
      Disjoint (TA ∪ A2.biUnion SL) (TB ∪ A3.biUnion SLB) := fun A2 A3 _ =>
    Finset.disjoint_of_subset_right
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
      (Finset.disjoint_union_left.mpr ⟨hd.TB, by
        rw [Finset.disjoint_biUnion_left]; exact fun c _ => hd.LB c⟩)
  refine ⟨⟨L2_cover_union hJA hJB, fun G hG => ?_,
    (L2_weight_union hw _ _).trans (add_le_add wJA wJB)⟩, fun A A' hAA => ⟨?_, ?_, ?_⟩⟩
  · rcases Finset.mem_union.mp hG with h | h
    · exact (sJA G h).trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans
        (hold ∅))
    · exact (sJB G h).trans ((Finset.subset_union_left.trans Finset.subset_union_right).trans
        (hold ∅))
  · intro F hF
    obtain ⟨hj, h1, h2⟩ := mem_jointEv.mp hF
    have ja : F ∉ JA := fun h => hj (Finset.mem_union_left _ h)
    have jb : F ∉ JB := fun h => hj (Finset.mem_union_right _ h)
    have hcov1 : Covered (momEv ∅ (fun c => (DAo c ∪ DAl c) ∪ (DBo c ∪ DBl c)) A ∩
        univ.filter (fun F => F ∉ JA ∧ F ∉ JB))
        (splitFam (wholeFam EAL) (primeFam (wholeFam EBL)) A) := by
      refine splitFam_covered (X1 := momEv JA (fun c => DAo c ∪ DAl c))
        (X2 := momEv JB (fun c => DBo c ∪ DBl c)) ?_
        (fun A2 => wholeFam_covered hAL A2)
        (prime_covered fun A2 _ => wholeFam_covered hBL A2)
      intro F hF
      obtain ⟨hF1, hF2⟩ := Finset.mem_inter.mp hF
      obtain ⟨-, ja', jb'⟩ := Finset.mem_filter.mp hF2
      have h' : ∀ c ∈ A, F ∈ DAo c ∪ DAl c ∨ F ∈ DBo c ∪ DBl c :=
        fun c hc => Finset.mem_union.mp ((mem_momEv.mp hF1).2 c hc)
      obtain ⟨A2, hA2, g1, g2⟩ := exists_split h'
      exact ⟨A2, hA2, mem_momEv.mpr ⟨ja', g1⟩, mem_momEv.mpr ⟨jb', g2⟩⟩
    exact cover_inter hcov1 (prime_covered hf A') F (Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨mem_momEv.mpr ⟨by simp, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ja, jb⟩⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩)
  · intro G hG
    obtain ⟨G1, g1, G2, g2, rfl⟩ := mem_pairFam.mp hG
    exact Finset.union_subset ((hsplit A G1 g1).trans ((hold A).trans Finset.subset_union_left))
      ((prime_subset sf A' G2 g2).trans (freshR_sub_old (TA := TA) (TB := TB) hc A'))
  · refine weight_pairFam_le hw (hsplit A) (prime_subset sf A') (hdisj A A' hAA) ?_
      (prime_weight wf A')
    exact splitFam_weight_le hw (T1 := fun A2 => TA ∪ A2.biUnion SL)
      (T2 := fun A3 => TB ∪ A3.biUnion SLB)
      (wholeFam_subset sAL) (prime_subset (T := fun A => TB ∪ A.biUnion SLB)
        (fun A _ => wholeFam_subset sBL A))
      (fun A2 _ => hTLB A2 (A \ A2) Finset.disjoint_sdiff)
      (wholeFam_weight hw wAL) (prime_weight fun A _ => wholeFam_weight hw wBL A)

/-- Other sector through retries, R4 (parallel to `other_retryG`). -/
theorem other_retryR {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (K : ℕ)
    {TA TB St0 : ℕ → Finset S} {SL SLB Src St0c : ℕ → C → Finset S}
    {JA JB R RR : ℕ → Finset (Finset S)} {DAo DAl DBo DBl f : ℕ → C → Finset (Finset S)}
    {EJA EJB : ℕ → Finset (Finset S)} {EAL EBL : ℕ → Finset C → Finset C → Finset (Finset S)}
    {Ef : ℕ → Finset C → Finset (Finset S)} {piA piB rho : ℝ} {gf : Finset C → ℝ}
    {muAL muBL : Finset C → Finset C → ℝ}
    (hJA : ∀ k < K, Covered (JA k) (EJA k)) (sJA : ∀ k < K, ∀ G ∈ EJA k, G ⊆ TA k)
    (wJA : ∀ k < K, weight w (EJA k) ≤ piA)
    (hJB : ∀ k < K, Covered (JB k) (EJB k)) (sJB : ∀ k < K, ∀ G ∈ EJB k, G ⊆ TB k)
    (wJB : ∀ k < K, weight w (EJB k) ≤ piB)
    (hAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv (JA k) (DAo k) (DAl k) A A') (EAL k A A'))
    (sAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ EAL k A A', G ⊆ TA k ∪ A'.biUnion (SL k))
    (wAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      weight w (EAL k A A') ≤ muAL A A')
    (hBL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv (JB k) (DBo k) (DBl k) A A') (EBL k A A'))
    (sBL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ EBL k A A', G ⊆ TB k ∪ A'.biUnion (SLB k))
    (wBL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      weight w (EBL k A A') ≤ muBL A A')
    (hf : ∀ k < K, ∀ A, A.Nonempty → Covered (momEv ∅ (f k) A) (Ef k A))
    (sf : ∀ k < K, ∀ A, A.Nonempty → ∀ G ∈ Ef k A,
      G ⊆ A.biUnion (freshR (Src k) (SL k) (SLB k) (St0c k)))
    (wf : ∀ k < K, ∀ A, A.Nonempty → weight w (Ef k A) ≤ gf A)
    (hs : ∀ k < K, Surv (TA k) (SL k)) (hsB : ∀ k < K, Surv (TB k) (SLB k))
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k) (Src k))
    (hc : ∀ k < K, ∀ c, St0c k c ⊆ St0 k)
    (hRc : ∀ k < K, Covered (R k) (RR k))
    (hRs : ∀ k < K, ∀ G ∈ RR k, G ⊆ oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k))
    (hRw : ∀ k < K, weight w (RR k) ≤ rho)
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (TB i ∪ univ.biUnion (SLB i)) (St0 i) (Src i))
        (attR (TA j) (SL j) (TB j ∪ univ.biUnion (SLB j)) (St0 j) (Src j)))
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muAL A A') (hmB : ∀ A A', 0 ≤ muBL A A')
    (hgf : ∀ A, 0 ≤ gf A) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    Contract2 w
      ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => JA k ∪ JB k) K ∪ prefixEv R K)
      (fun c => deliv R (fun k => (DAo k c ∪ DAl k c) ∪ (DBo k c ∪ DBl k c)) K)
      (fun c => deliv R (fun k => f k c) K) ((piA + piB) / (1 - rho) + rho ^ K)
      (fun A A' => (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime (wholeMu muBL) (A \ A2)) *
        prime gf A' / (1 - rho)) := by
  have one := fun k (hk : k < K) => other_attemptR hw (hJA k hk) (sJA k hk) (wJA k hk)
    (hJB k hk) (sJB k hk) (wJB k hk) (hAL k hk) (sAL k hk) (wAL k hk) (hBL k hk) (sBL k hk)
    (wBL k hk) (hf k hk) (sf k hk) (wf k hk) (hs k hk) (hsB k hk) (hd k hk) (hc k hk)
  refine retry_contract2 hw K (R := R) (RR := RR) (J := fun k => JA k ∪ JB k)
    (EJ := fun k => EJA k ∪ EJB k)
    (Old := fun k => oldR (TA k) (SL k) (TB k ∪ univ.biUnion (SLB k)) (St0 k))
    (Src := Src) (D1 := fun k c => (DAo k c ∪ DAl k c) ∪ (DBo k c ∪ DBl k c)) (D2 := f)
    (ED := fun k A A' => pairFam (splitFam (wholeFam (EAL k)) (primeFam (wholeFam (EBL k))) A)
      (primeFam (Ef k) A'))
    hRc hRs hRw (fun k hk => (one k hk).1.1) (fun k hk => (one k hk).1.2.1)
    (fun k hk => (one k hk).1.2.2)
    (fun k hk A A' hAA _ => ((one k hk).2 A A' hAA).1)
    (fun k hk A A' hAA _ => ((one k hk).2 A A' hAA).2.1)
    (fun k hk A A' hAA _ => ((one k hk).2 A A' hAA).2.2) hdis hrho0 hrho1 (add_nonneg hpA hpB) ?_
  intro A A'
  exact mul_nonneg (Finset.sum_nonneg fun A2 _ => mul_nonneg (wholeMu_nonneg hmA _)
    (prime_nonneg (wholeMu_nonneg hmB) _)) (prime_nonneg hgf _)

end Other

end Shared

#print axioms Shared.mkShR_valid
#print axioms Shared.disj_Tinh_freshR
#print axioms Shared.rejR_sub
#print axioms Shared.check_contractR
#print axioms Shared.other_attemptR
#print axioms Shared.other_retryR

end FTQC
