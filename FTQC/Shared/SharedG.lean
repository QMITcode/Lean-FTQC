/-
Stage 7, R1 + R2 for ONE CHECK (one attempt and retries), checked sector and other sector.

R1. The rejecting step events of attempt `k` may be covered inside `St0 k ∪ L_k(C)`, where
`L_k(C) = ⋃_c SL k c` are the latest-step sources of the SURVIVOR copy of attempt `k` (at any
coordinates). They must still avoid this step's fresh-dirt sources `Src k c` and everything of
the other attempts (`StepDisj`, `hdis`, as in stage 4). Stage 4 (`check_contract2`) asked for
`St0 k` only (REPORT4 F4, REPORT6 F6).

R2. The step rates are general MOMENT FUNCTIONS `gm, gf : Finset C → ℝ` (nonnegative): the
partner-side step dirt `M` on `A` is covered with weight `≤ gm A`, the fresh dirt on `A` with
weight `≤ gf A`. Per-column rates are the special case `gm A = ∏_{c∈A} q_m c` (`colRate`);
stage 4's column-uniform rates are `gm A = q_m ^ |A|`.

The one-attempt calculus of stage 4 (`Shared.lean`) is reused unchanged: its cover and support
lemmas do not depend on the scalar rate field `qg` of `ShData`; `mkShG` fills that field with
a number that dominates every fresh-dirt weight (`qDummy`), and only the weight lemma of the
joint output is re-proved with the moment function (`jointOut_weightG`).

Built on stages 1-4, all unchanged.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Moment functions as step rates -/

/-- Step contract with a general moment function: for nonempty `A`, "`A ⊆ M`" is covered
inside `⋃_{c∈A} Src c` with weight `≤ g A`. -/
def StepContractG [Fintype S] (w : S → ℝ) (Src : C → Finset S) (M : C → Finset (Finset S))
    (g : Finset C → ℝ) : Prop :=
  ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
    Covered (momEv ∅ M A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧ weight w E ≤ g A

/-- Per-column rates: `∏_{c∈A} q c`. -/
def colRate (q : C → ℝ) (A : Finset C) : ℝ := ∏ c ∈ A, q c

/-- Column-uniform rates: `q ^ |A|`. -/
def powRate (q : ℝ) (A : Finset C) : ℝ := q ^ A.card

lemma colRate_const (q : ℝ) : colRate (fun _ : C => q) = powRate q := by
  funext A; simp [colRate, powRate]

lemma colRate_nonneg {q : C → ℝ} (h : ∀ c, 0 ≤ q c) (A : Finset C) : 0 ≤ colRate q A :=
  Finset.prod_nonneg fun c _ => h c

lemma powRate_nonneg {q : ℝ} (h : 0 ≤ q) (A : Finset C) : 0 ≤ powRate q A := pow_nonneg h _

lemma stepContractG_pow [Fintype S] {w : S → ℝ} {Src : C → Finset S} {M : C → Finset (Finset S)}
    {q : ℝ} : StepContract w Src M q ↔ StepContractG w Src M (powRate q) := Iff.rfl

lemma prime_powRate (q : ℝ) : prime (powRate q : Finset C → ℝ) = powRate q := by
  funext A; unfold prime powRate; split_ifs with h
  · rw [h]; simp
  · rfl

/-- `μ_Y(A) = ∑_{A2 ⊆ A} μ'(A2) g'(A \ A2)` -/
def muYG (mu g : Finset C → ℝ) (A : Finset C) : ℝ :=
  ∑ A2 ∈ A.powerset, prime mu A2 * prime g (A \ A2)

lemma muYG_pow (mu : Finset C → ℝ) (q : ℝ) : muYG mu (powRate q) = muYn mu q := by
  funext A; unfold muYG muYn; rw [prime_powRate]; rfl

lemma muYG_nonneg {mu g : Finset C → ℝ} (h : ∀ A, 0 ≤ mu A) (hg : ∀ A, 0 ≤ g A) (A : Finset C) :
    0 ≤ muYG mu g A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (prime_nonneg h _) (prime_nonneg hg _)

/-! ### Building one attempt with moment-function rates -/

section Build

variable [Fintype S] [Fintype C]

/-- the chosen fresh-dirt family -/
noncomputable def efG (w : S → ℝ) (Src : C → Finset S) (f : C → Finset (Finset S))
    (gf : Finset C → ℝ) (A : Finset C) : Finset (Finset S) :=
  pick fun E => Covered (momEv ∅ f A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧ weight w E ≤ gf A

/-- a scalar that dominates every fresh-dirt weight; it only fills the (unused) scalar-rate
field of `ShData` -/
noncomputable def qDummy (w : S → ℝ) (Src : C → Finset S) (f : C → Finset (Finset S))
    (gf : Finset C → ℝ) : ℝ :=
  1 + ∑ A ∈ (univ : Finset C).powerset, weight w (efG w Src f gf A)

lemma qDummy_ge {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (Src : C → Finset S)
    (f : C → Finset (Finset S)) (gf : Finset C → ℝ) {A : Finset C} (hA : A.Nonempty) :
    weight w (efG w Src f gf A) ≤ qDummy w Src f gf ^ A.card := by
  have h0 : ∀ A', 0 ≤ weight w (efG w Src f gf A') := fun A' => weight_nonneg hw _
  have h1 : weight w (efG w Src f gf A) ≤
      ∑ A' ∈ (univ : Finset C).powerset, weight w (efG w Src f gf A') :=
    Finset.single_le_sum (fun A' _ => h0 A') (Finset.mem_powerset.mpr (Finset.subset_univ A))
  have h2 : 0 ≤ ∑ A' ∈ (univ : Finset C).powerset, weight w (efG w Src f gf A') :=
    Finset.sum_nonneg fun A' _ => h0 A'
  have hq : (1 : ℝ) ≤ qDummy w Src f gf := by unfold qDummy; linarith
  have hc : A.card ≠ 0 := (Finset.card_pos.mpr hA).ne'
  calc weight w (efG w Src f gf A) ≤ qDummy w Src f gf := by unfold qDummy; linarith
    _ ≤ qDummy w Src f gf ^ A.card := le_self_pow₀ hq hc

/-- One attempt with shared sources and moment-function rates (as `mkSh`). -/
noncomputable def mkShG (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M f : C → Finset (Finset S)) (piA piB : ℝ) (gm gf : Finset C → ℝ)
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
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ gm A) A
  Ef := efG w Src f gf
  piA := piA
  piB := piB
  qg := qDummy w Src f gf
  muAL := muA
  muY := muYG (wholeMu muB) gm

theorem mkShG_valid {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA SB St0 : Finset S}
    {SL Src : C → Finset S} {JA JB : Finset (Finset S)}
    {DAo DAl DBo DBl M f : C → Finset (Finset S)} {piA piB : ℝ} {gm gf : Finset C → ℝ}
    {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA)
    (hB : Contract w SB JB (fun c => DBo c ∪ DBl c) piB (wholeMu muB))
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ gm A)
    (hf : StepContractG w Src f gf) (hs : Surv TA SL) (hd : StepDisj TA SL SB St0 Src) :
    (mkShG w TA SL SB St0 Src JA JB DAo DAl DBo DBl M f piA piB gm gf muA muB).Valid w := by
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
        (prime_covered fun A h => (pick_spec (hB.2 A h)).1)
        (prime_covered fun A h => (pick_spec (hM A h)).1)
      intro F hF
      obtain ⟨jb, h⟩ := mem_momEv.mp hF
      have h' : ∀ c ∈ A, F ∈ DBo c ∪ DBl c ∨ F ∈ M c :=
        fun c hc => Finset.mem_union.mp (h c hc)
      obtain ⟨A', hA', h1, h2⟩ := exists_split h'
      exact ⟨A', hA', mem_momEv.mpr ⟨jb, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩
    Y_sub := fun A _ => by
      refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
      · exact (prime_subset (T := fun _ => SB) (fun A h => (pick_spec (hB.2 A h)).2.1) A' G
          hG).trans Finset.subset_union_left
      · exact ((prime_subset (T := fun A => St0 ∪ A.biUnion SL)
          (fun A h => (pick_spec (hM A h)).2.1) (A \ A') G hG).trans
          (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset))).trans
          Finset.subset_union_right
    Y_wt := fun A _ =>
      splitFam_weight_le hw (T1 := fun _ => SB) (T2 := fun A => St0 ∪ A.biUnion SL)
        (m1 := prime (wholeMu muB)) (m2 := prime gm)
        (prime_subset (T := fun _ => SB) fun A h => (pick_spec (hB.2 A h)).2.1)
        (prime_subset (T := fun A => St0 ∪ A.biUnion SL) fun A h => (pick_spec (hM A h)).2.1)
        (fun A' _ => Finset.disjoint_union_right.mpr
          ⟨hd.B0, disj_biUnion_of (fun c => (hd.LB c).symm) _⟩)
        (prime_weight fun A h => (pick_spec (hB.2 A h)).2.2)
        (prime_weight fun A h => (pick_spec (hM A h)).2.2)
    f_cov := fun A h => (pick_spec (hf A h)).1
    f_sub := fun A h => (pick_spec (hf A h)).2.1
    f_wt := fun A h => qDummy_ge hw Src f gf h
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

lemma mkShG_Ef_wt {w : S → ℝ} {Src : C → Finset S} {f : C → Finset (Finset S)}
    {gf : Finset C → ℝ} (hf : StepContractG w Src f gf) {A : Finset C} (hA : A.Nonempty) :
    weight w (efG w Src f gf A) ≤ gf A := (pick_spec (hf A hA)).2.2

/-- R1: the old region of an attempt contains the output's old region, the step region and
the survivor's latest-step sources (so the relaxed rejection support stays inside it). -/
lemma mkShG_oldRS (w : S → ℝ) (TA : Finset S) (SL : C → Finset S) (SB St0 : Finset S)
    (Src : C → Finset S) (JA JB : Finset (Finset S))
    (DAo DAl DBo DBl M f : C → Finset (Finset S)) (piA piB : ℝ) (gm gf : Finset C → ℝ)
    (muA muB : Finset C → Finset C → ℝ) :
    (mkShG w TA SL SB St0 Src JA JB DAo DAl DBo DBl M f piA piB gm gf muA muB).Old ∪
      (St0 ∪ univ.biUnion SL) ⊆ oldR TA SL SB St0 := by
  intro x hx
  change x ∈ TA ∪ univ.biUnion SL ∪ (SB ∪ (St0 ∪ univ.biUnion SL)) ∪ (St0 ∪ univ.biUnion SL)
    at hx
  unfold oldR
  simp only [Finset.mem_union] at hx ⊢
  tauto

end Build

/-! ### The joint output weight with a moment-function fresh rate -/

section OneG

variable [Fintype S] {d : ShData S C} {w : S → ℝ}

theorem jointOut_weightG (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) {gf : Finset C → ℝ}
    (hf : ∀ A, A.Nonempty → weight w (d.Ef A) ≤ gf A) {A A' : Finset C} (h : Disjoint A A') :
    weight w (d.EJt A A') ≤ prime d.inh A * prime gf A' :=
  weight_pairFam_le hw (prime_subset (T := d.Tinh) (fun _ h => inh_subset hv h) A)
    (prime_subset hv.f_sub A') (hv.disj_Tinh_Src h)
    (prime_weight (fun _ h => inh_weight hw hv h) A) (prime_weight hf A')

end OneG

/-! ### Numbers of one check with moment-function rates -/

section Numbers

def muYsG (muB : Finset C → Finset C → ℝ) (gm : Finset C → ℝ) (A : Finset C) : ℝ :=
  muYG (wholeMu muB) gm A

def junkG [Fintype C] (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (gm : Finset C → ℝ)
    (wmin : ℕ) : ℝ :=
  piA * piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
    ∑ A2 ∈ A0.powerset, wholeMu muA A2 * prime (muYsG muB gm) (A0 \ A2)

def zbG (piB : ℝ) (muB : Finset C → Finset C → ℝ) (gm : Finset C → ℝ) (A : Finset C) : ℝ :=
  if A = ∅ then 1 else muYsG muB gm A + piB

def inhG (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (gm : Finset C → ℝ)
    (A1 : Finset C) : ℝ :=
  ∑ A2 ∈ A1.powerset, muA A2 (A1 \ A2) * zbG piB muB gm A2 + piA * muYsG muB gm A1

def jointG (piA piB : ℝ) (muA muB : Finset C → Finset C → ℝ) (gm gf : Finset C → ℝ)
    (A A' : Finset C) : ℝ :=
  prime (inhG piA piB muA muB gm) A * prime gf A'

variable {piA piB : ℝ} {muA muB : Finset C → Finset C → ℝ} {gm gf : Finset C → ℝ}

lemma muYsG_nonneg (hB : ∀ A A', 0 ≤ muB A A') (hg : ∀ A, 0 ≤ gm A) (A : Finset C) :
    0 ≤ muYsG muB gm A :=
  muYG_nonneg (wholeMu_nonneg hB) hg A

lemma junkG_nonneg [Fintype C] (wmin : ℕ) (hpA : 0 ≤ piA) (hpB : 0 ≤ piB)
    (hA : ∀ A A', 0 ≤ muA A A') (hB : ∀ A A', 0 ≤ muB A A') (hg : ∀ A, 0 ≤ gm A) :
    0 ≤ junkG piA piB muA muB gm wmin :=
  add_nonneg (mul_nonneg hpA hpB) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (wholeMu_nonneg hA _) (prime_nonneg (muYsG_nonneg hB hg) _))

lemma inhG_nonneg (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hg : ∀ A, 0 ≤ gm A) (A1 : Finset C) :
    0 ≤ inhG piA piB muA muB gm A1 := by
  unfold inhG
  refine add_nonneg (Finset.sum_nonneg fun A2 _ => mul_nonneg (hA _ _) ?_)
    (mul_nonneg hpA (muYsG_nonneg hB hg _))
  unfold zbG; split_ifs
  · exact zero_le_one
  · exact add_nonneg (muYsG_nonneg hB hg _) hpB

lemma jointG_nonneg (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hg : ∀ A, 0 ≤ gm A) (hf : ∀ A, 0 ≤ gf A) (A A' : Finset C) :
    0 ≤ jointG piA piB muA muB gm gf A A' :=
  mul_nonneg (prime_nonneg (inhG_nonneg hpA hpB hA hB hg) _) (prime_nonneg hf _)

/-- With column-uniform rates the new numbers are those of stage 4. -/
lemma junkG_pow [Fintype C] (qm : ℝ) (wmin : ℕ) :
    junkG piA piB muA muB (powRate qm) wmin = junkS piA piB muA muB qm wmin := by
  unfold junkG junkS muYsG muYs; rw [muYG_pow]

lemma jointG_pow (qm qg : ℝ) :
    jointG piA piB muA muB (powRate qm) (powRate qg) = jointS piA piB muA muB qm qg := by
  funext A A'
  unfold jointG jointS inhG inhS zbG zbS muYsG muYs
  rw [muYG_pow, prime_powRate]; rfl

end Numbers

/-! ### One check with retries: R1 + R2 -/

section Check

variable [Fintype S] [Fintype C]

/-- The relaxed rejection support stays in the attempt's old region. -/
lemma rejG_sub {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA TB St0 : Finset S} {SL SLB Src : C → Finset S}
    {JA JB R Rstep : Finset (Finset S)} {DAo DAl DBo DBl M f : C → Finset (Finset S)}
    {piA piB rhoStep : ℝ} {gm gf : Finset C → ℝ} {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA) (hB : Contract2 w TB SLB JB DBo DBl piB muB)
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ gm A)
    (hf : StepContractG w Src f gf)
    (hRs : ∃ E : Finset (Finset S), Covered Rstep E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ univ.biUnion SL) ∧ weight w E ≤ rhoStep)
    (hacc : ∀ F ∈ R, F ∈ JA ∨ F ∈ JB ∨ (∃ c, F ∈ DAo c ∪ DAl c) ∨
      (∃ c, F ∈ DBo c ∪ DBl c) ∨ F ∈ Rstep)
    (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) :
    ∃ RR : Finset (Finset S), Covered R RR ∧
      (∀ G ∈ RR, G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0) ∧
      weight w RR ≤ rhoS piA piB muA muB rhoStep := by
  classical
  have hBw := hB.whole hw
  have hv := mkShG_valid (gm := gm) (gf := gf) (piA := piA) hw hA hBw hM hf hs hd
  obtain ⟨ER, cER, sER, wER⟩ := hRs
  have hEB1 : ∀ c : C, ∃ E : Finset (Finset S),
      Covered (momEv JB (fun c => DBo c ∪ DBl c) {c}) E ∧
      (∀ G ∈ E, G ⊆ TB ∪ univ.biUnion SLB) ∧ weight w E ≤ wholeMu muB {c} :=
    fun c => hBw.2 {c} (Finset.singleton_nonempty c)
  choose EB1 cEB1 sEB1 wEB1 using hEB1
  refine ⟨_, Shared.reject_covered hv hacc cEB1 cER, fun G hG => ?_,
    Shared.reject_weight hw hv wEB1 wER⟩
  exact ((Shared.reject_subset hv sEB1 sER) G hG).trans
    (mkShG_oldRS w TA SL (TB ∪ univ.biUnion SLB) St0 Src JA JB DAo DAl DBo DBl M f piA piB gm gf
      muA muB)

/-- R1 + R2: ONE CHECK WITH SHARED SOURCES AND `K` ATTEMPTS, rejecting step events covered
inside `St0 k ∪ L_k(C)` (the survivor copy's latest-step sources), step rates given by
moment functions `gm`, `gf`. Conclusion as in `check_contract2`: the delivered block has the
joint contract on `⋃_k oldR_k` with latest-step sources `c ↦ ⋃_k Src k c`. -/
theorem check_contractG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (wmin K : ℕ)
    (TA TB St0 : ℕ → Finset S) (SL SLB Src : ℕ → C → Finset S)
    (JA JB : ℕ → Finset (Finset S)) (DAo DAl DBo DBl M f : ℕ → C → Finset (Finset S))
    (R Rstep : ℕ → Finset (Finset S)) (piA piB rhoStep : ℝ) (gm gf : Finset C → ℝ)
    (muA muB : Finset C → Finset C → ℝ)
    (hA : ∀ k < K, Contract2 w (TA k) (SL k) (JA k) (DAo k) (DAl k) piA muA)
    (hB : ∀ k < K, Contract2 w (TB k) (SLB k) (JB k) (DBo k) (DBl k) piB muB)
    (hM : ∀ k < K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
      Covered (momEv ∅ (M k) A) E ∧ (∀ G ∈ E, G ⊆ St0 k ∪ A.biUnion (SL k)) ∧
      weight w E ≤ gm A)
    (hf : ∀ k < K, StepContractG w (Src k) (f k) gf)
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧
      (∀ G ∈ E, G ⊆ St0 k ∪ univ.biUnion (SL k)) ∧ weight w E ≤ rhoStep)
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ JA k ∨ F ∈ JB k ∨ (∃ c, F ∈ DAo k c ∪ DAl k c) ∨
      (∃ c, F ∈ DBo k c ∪ DBl k c) ∨ F ∈ Rstep k)
    (hs : ∀ k < K, Surv (TA k) (SL k))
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
  let SBs : ℕ → Finset S := fun k => TB k ∪ univ.biUnion (SLB k)
  let Old : ℕ → Finset S := fun k => oldR (TA k) (SL k) (SBs k) (St0 k)
  let dd : ℕ → ShData S C := fun k => mkShG w (TA k) (SL k) (SBs k) (St0 k) (Src k) (JA k)
    (JB k) (DAo k) (DAl k) (DBo k) (DBl k) (M k) (f k) piA piB gm gf muA muB
  have hBw : ∀ k < K, Contract w (SBs k) (JB k) (fun c => DBo k c ∪ DBl k c) piB
      (wholeMu muB) := fun k hk => (hB k hk).whole hw
  have hv : ∀ k < K, (dd k).Valid w := fun k hk =>
    mkShG_valid hw (hA k hk) (hBw k hk) (hM k hk) (hf k hk) (hs k hk) (hd k hk)
  have hOld' : ∀ k, (dd k).Old ⊆ Old k := fun k =>
    Finset.subset_union_left.trans (mkShG_oldRS w (TA k) (SL k) (SBs k) (St0 k) (Src k) (JA k)
      (JB k) (DAo k) (DAl k) (DBo k) (DBl k) (M k) (f k) piA piB gm gf muA muB)
  have hrej : ∀ k < K, ∃ RR : Finset (Finset S), Covered (R k) RR ∧
      (∀ G ∈ RR, G ⊆ Old k) ∧ weight w RR ≤ rhoS piA piB muA muB rhoStep := fun k hk =>
    rejG_sub (gm := gm) (gf := gf) hw (hA k hk) (hB k hk) (hM k hk) (hf k hk) (hRs k hk)
      (hacc k hk) (hs k hk) (hd k hk)
  choose! RR hRc hRsub hRw using hrej
  have hrho0 := rhoS_nonneg (rs := rhoStep) hpA hpB hmA hmB hr
  exact retry_contract2 hw K (R := R) (RR := RR) (J := fun k => (dd k).ev.Jout wmin)
    (EJ := fun k => (dd k).EJ wmin) (Old := Old) (Src := Src)
    (D1 := fun k => (dd k).ev.inhD) (D2 := f) (ED := fun k => (dd k).EJt)
    (rho := rhoS piA piB muA muB rhoStep) (cJ := junkG piA piB muA muB gm wmin)
    (cD := jointG piA piB muA muB gm gf)
    hRc hRsub hRw
    (fun k hk => junk_covered (hv k hk) wmin)
    (fun k hk G hG => (junk_subset (hv k hk) wmin G hG).trans (hOld' k))
    (fun k hk => junk_weight hw (hv k hk) wmin)
    (fun k hk A A' _ _ => jointOut_covered (hv k hk) wmin A A')
    (fun k hk A A' _ _ G hG => ((jointOut_subset (hv k hk) A A') G hG).trans
      (Finset.union_subset_union (hOld' k) (Finset.Subset.refl _)))
    (fun k hk A A' hAA _ => jointOut_weightG hw (hv k hk)
      (fun A hA => mkShG_Ef_wt (hf k hk) hA) hAA)
    hdis hrho0 hrho1 (junkG_nonneg wmin hpA hpB hmA hmB hgm)
    (jointG_nonneg hpA hpB hmA hmB hgm hgf)

/-- R1 alone, with stage 4's column-uniform rates and stage 4's numbers: `check_contract2`
with the rejecting step events allowed inside `St0 k ∪ L_k(C)`. -/
theorem check_contract2R {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (wmin K : ℕ)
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
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧
      (∀ G ∈ E, G ⊆ St0 k ∪ univ.biUnion (SL k)) ∧ weight w E ≤ rhoStep)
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
  have h := check_contractG hw wmin K TA TB St0 SL SLB Src JA JB DAo DAl DBo DBl M f R Rstep
    piA piB rhoStep (powRate qm) (powRate qg) muA muB hA hB hM hf hRs hacc hs hd hdis
    hpA hpB hmA hmB (powRate_nonneg hqm) (powRate_nonneg hqg) hr hrho1
  rw [junkG_pow, jointG_pow] at h
  exact h

end Check

/-! ### The other sector with a moment-function fresh rate -/

section Other

variable [Fintype S] [Fintype C]

/-- Other sector, one attempt, fresh dirt with moment function `gf` (as `other_attempt`). -/
theorem other_attemptG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA SB : Finset S}
    {SL Src : C → Finset S} {JA JB : Finset (Finset S)} {DAo DAl DB f : C → Finset (Finset S)}
    {EJA EJB : Finset (Finset S)} {EAL : Finset C → Finset C → Finset (Finset S)}
    {EB Ef : Finset C → Finset (Finset S)} {piA piB : ℝ} {gf : Finset C → ℝ}
    {muAL : Finset C → Finset C → ℝ} {muB : Finset C → ℝ}
    (hJA : Covered JA EJA) (sJA : ∀ G ∈ EJA, G ⊆ TA) (wJA : weight w EJA ≤ piA)
    (hJB : Covered JB EJB) (sJB : ∀ G ∈ EJB, G ⊆ SB) (wJB : weight w EJB ≤ piB)
    (hAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv JA DAo DAl A A') (EAL A A'))
    (sAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → ∀ G ∈ EAL A A', G ⊆ TA ∪ A'.biUnion SL)
    (wAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (EAL A A') ≤ muAL A A')
    (hB : ∀ A, A.Nonempty → Covered (momEv JB DB A) (EB A))
    (sB : ∀ A, A.Nonempty → ∀ G ∈ EB A, G ⊆ SB)
    (wB : ∀ A, A.Nonempty → weight w (EB A) ≤ muB A)
    (hf : ∀ A, A.Nonempty → Covered (momEv ∅ f A) (Ef A))
    (sf : ∀ A, A.Nonempty → ∀ G ∈ Ef A, G ⊆ A.biUnion Src)
    (wf : ∀ A, A.Nonempty → weight w (Ef A) ≤ gf A)
    (dTB : Disjoint TA SB) (dLB : ∀ c, Disjoint (SL c) SB) (dTS : ∀ c, Disjoint TA (Src c))
    (dLS : ∀ c c', Disjoint (SL c) (Src c')) (dBS : ∀ c, Disjoint SB (Src c)) :
    (Covered (JA ∪ JB) (EJA ∪ EJB) ∧ (∀ G ∈ EJA ∪ EJB, G ⊆ TA ∪ univ.biUnion SL ∪ SB) ∧
      weight w (EJA ∪ EJB) ≤ piA + piB) ∧
    ∀ A A' : Finset C,
      Covered (jointEv (JA ∪ JB) (fun c => (DAo c ∪ DAl c) ∪ DB c) f A A')
        (pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A')) ∧
      (∀ G ∈ pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A'),
        G ⊆ (TA ∪ univ.biUnion SL ∪ SB) ∪ A'.biUnion Src) ∧
      weight w (pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A')) ≤
        (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime muB (A \ A2)) * prime gf A' := by
  have hTLB : ∀ A2 : Finset C, Disjoint (TA ∪ A2.biUnion SL) SB := fun A2 =>
    Finset.disjoint_union_left.mpr ⟨dTB, by
      rw [Finset.disjoint_biUnion_left]; exact fun c _ => dLB c⟩
  have hsplit_sub : ∀ A : Finset C, ∀ G ∈ splitFam (wholeFam EAL) (primeFam EB) A,
      G ⊆ TA ∪ univ.biUnion SL ∪ SB := fun A =>
    splitFam_subset
      (fun A2 _ G hG => ((wholeFam_subset sAL A2 G hG).trans
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))).trans
        Finset.subset_union_left)
      (fun A2 _ G hG => (prime_subset (T := fun _ => SB) sB _ G hG).trans
        Finset.subset_union_right)
  have hdisj : ∀ A' : Finset C, Disjoint (TA ∪ univ.biUnion SL ∪ SB) (A'.biUnion Src) :=
    fun A' => Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disj_biUnion_of dTS A', biUnion_disj_all dLS univ A'⟩, disj_biUnion_of dBS A'⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, ∀ A, A.Nonempty → weight w (Ef A) ≤ q ^ A.card := by
    refine ⟨1 + ∑ A ∈ (univ : Finset C).powerset, weight w (Ef A), fun A hA => ?_⟩
    have h0 : ∀ A', 0 ≤ weight w (Ef A') := fun A' => weight_nonneg hw _
    have h1 : weight w (Ef A) ≤ ∑ A' ∈ (univ : Finset C).powerset, weight w (Ef A') :=
      Finset.single_le_sum (fun A' _ => h0 A') (Finset.mem_powerset.mpr (Finset.subset_univ A))
    have h2 : 0 ≤ ∑ A' ∈ (univ : Finset C).powerset, weight w (Ef A') :=
      Finset.sum_nonneg fun A' _ => h0 A'
    have hq1 : (1 : ℝ) ≤ 1 + ∑ A' ∈ (univ : Finset C).powerset, weight w (Ef A') := by linarith
    exact (by linarith : weight w (Ef A) ≤ 1 + ∑ A' ∈ (univ : Finset C).powerset,
      weight w (Ef A')).trans (le_self_pow₀ hq1 (Finset.card_pos.mpr hA).ne')
  obtain ⟨hj, hjoint⟩ := other_attempt hw hJA sJA wJA hJB sJB wJB hAL sAL wAL hB sB wB hf sf hq
    dTB dLB dTS dLS dBS
  refine ⟨hj, fun A A' => ⟨(hjoint A A').1, (hjoint A A').2.1, ?_⟩⟩
  refine weight_pairFam_le hw (hsplit_sub A) (prime_subset sf A') (hdisj A') ?_
    (prime_weight wf A')
  exact splitFam_weight_le hw (T1 := fun A2 => TA ∪ A2.biUnion SL) (T2 := fun _ => SB)
    (wholeFam_subset sAL) (prime_subset (T := fun _ => SB) sB) (fun A2 _ => hTLB A2)
    (wholeFam_weight hw wAL) (prime_weight wB)

/-- Other sector through retries, moment-function fresh rate (as `other_retry`). -/
theorem other_retryG {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (K : ℕ)
    {TA SB St0 : ℕ → Finset S} {SL Src : ℕ → C → Finset S}
    {JA JB R RR : ℕ → Finset (Finset S)} {DAo DAl DB f : ℕ → C → Finset (Finset S)}
    {EJA EJB : ℕ → Finset (Finset S)} {EAL : ℕ → Finset C → Finset C → Finset (Finset S)}
    {EB Ef : ℕ → Finset C → Finset (Finset S)} {piA piB rho : ℝ} {gf : Finset C → ℝ}
    {muAL : Finset C → Finset C → ℝ} {muB : Finset C → ℝ}
    (hJA : ∀ k < K, Covered (JA k) (EJA k)) (sJA : ∀ k < K, ∀ G ∈ EJA k, G ⊆ TA k)
    (wJA : ∀ k < K, weight w (EJA k) ≤ piA)
    (hJB : ∀ k < K, Covered (JB k) (EJB k)) (sJB : ∀ k < K, ∀ G ∈ EJB k, G ⊆ SB k)
    (wJB : ∀ k < K, weight w (EJB k) ≤ piB)
    (hAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv (JA k) (DAo k) (DAl k) A A') (EAL k A A'))
    (sAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ EAL k A A', G ⊆ TA k ∪ A'.biUnion (SL k))
    (wAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      weight w (EAL k A A') ≤ muAL A A')
    (hB : ∀ k < K, ∀ A, A.Nonempty → Covered (momEv (JB k) (DB k) A) (EB k A))
    (sB : ∀ k < K, ∀ A, A.Nonempty → ∀ G ∈ EB k A, G ⊆ SB k)
    (wB : ∀ k < K, ∀ A, A.Nonempty → weight w (EB k A) ≤ muB A)
    (hf : ∀ k < K, ∀ A, A.Nonempty → Covered (momEv ∅ (f k) A) (Ef k A))
    (sf : ∀ k < K, ∀ A, A.Nonempty → ∀ G ∈ Ef k A, G ⊆ A.biUnion (Src k))
    (wf : ∀ k < K, ∀ A, A.Nonempty → weight w (Ef k A) ≤ gf A)
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (SB k) (St0 k) (Src k))
    (hRc : ∀ k < K, Covered (R k) (RR k))
    (hRs : ∀ k < K, ∀ G ∈ RR k, G ⊆ oldR (TA k) (SL k) (SB k) (St0 k))
    (hRw : ∀ k < K, weight w (RR k) ≤ rho)
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (SB i) (St0 i) (Src i))
        (attR (TA j) (SL j) (SB j) (St0 j) (Src j)))
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muAL A A') (hmB : ∀ A, 0 ≤ muB A)
    (hgf : ∀ A, 0 ≤ gf A) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    Contract2 w ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (SB k) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => JA k ∪ JB k) K ∪ prefixEv R K)
      (fun c => deliv R (fun k => (DAo k c ∪ DAl k c) ∪ DB k c) K)
      (fun c => deliv R (fun k => f k c) K) ((piA + piB) / (1 - rho) + rho ^ K)
      (fun A A' => (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime muB (A \ A2)) * prime gf A' /
        (1 - rho)) := by
  have one := fun k (hk : k < K) => other_attemptG hw (hJA k hk) (sJA k hk) (wJA k hk)
    (hJB k hk) (sJB k hk) (wJB k hk) (hAL k hk) (sAL k hk) (wAL k hk) (hB k hk) (sB k hk)
    (wB k hk) (hf k hk) (sf k hk) (wf k hk) (hd k hk).TB (hd k hk).LB (hd k hk).TS
    (hd k hk).LS (hd k hk).BS
  have hsub : ∀ k, TA k ∪ univ.biUnion (SL k) ∪ SB k ⊆ oldR (TA k) (SL k) (SB k) (St0 k) :=
    fun k => Finset.subset_union_left
  refine retry_contract2 hw K (R := R) (RR := RR) (J := fun k => JA k ∪ JB k)
    (EJ := fun k => EJA k ∪ EJB k) (Old := fun k => oldR (TA k) (SL k) (SB k) (St0 k))
    (Src := Src) (D1 := fun k c => (DAo k c ∪ DAl k c) ∪ DB k c) (D2 := f)
    (ED := fun k A A' => pairFam (splitFam (wholeFam (EAL k)) (primeFam (EB k)) A)
      (primeFam (Ef k) A'))
    hRc hRs hRw (fun k hk => (one k hk).1.1)
    (fun k hk G hG => ((one k hk).1.2.1 G hG).trans (hsub k)) (fun k hk => (one k hk).1.2.2)
    (fun k hk A A' _ _ => ((one k hk).2 A A').1)
    (fun k hk A A' _ _ G hG => (((one k hk).2 A A').2.1 G hG).trans
      (Finset.union_subset_union (hsub k) (Finset.Subset.refl _)))
    (fun k hk A A' _ _ => ((one k hk).2 A A').2.2) hdis hrho0 hrho1 (add_nonneg hpA hpB) ?_
  intro A A'
  exact mul_nonneg (Finset.sum_nonneg fun A2 _ => mul_nonneg (wholeMu_nonneg hmA _)
    (prime_nonneg hmB _)) (prime_nonneg hgf _)

end Other

end Shared

#print axioms Shared.mkShG_valid
#print axioms Shared.jointOut_weightG
#print axioms Shared.rejG_sub
#print axioms Shared.check_contractG
#print axioms Shared.check_contract2R
#print axioms Shared.other_attemptG
#print axioms Shared.other_retryG

end FTQC
