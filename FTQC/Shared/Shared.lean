/-
Stage 4, part 1: ONE ATTEMPT of one check of the checked sector with SHARED SOURCES.

The survivor's dirty set is `D_A c = DAo c ∪ DAl c` (older dirt, dirt of its latest step).
The survivor's contract is a JOINT (old, last) contract: for disjoint coordinate sets
`A, A'` (not both empty), "not `J_A`, `A ⊆ DAo`, `A' ⊆ DAl`" is covered inside
`TA ∪ ⋃_{c ∈ A'} SrcL c`. The partner's side `Y c = DB c ∪ Mc c` is covered inside an
abstract region `U A` that may meet the survivor's latest-step sources `SrcL c` only at
`c ∈ A` (hypotheses `dTU`, `dUL`, `dUS`, ...). The filter rule is the stage-2 rule
(`CheckData.Jout`, `CheckData.Dout`, `CheckData.inhD`) applied to `D_A = DAo ∪ DAl`.

Built on CoverAlgebra (stage 1), FilterCalculus (stage 2), SectorsRetry (stage 3), all
unchanged.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### Generic: joint events, the two-argument primed convention, whole-dirt families -/

section Generic

variable [Fintype S]

/-- The joint event "not `N`, every `c ∈ A` in `D1 c`, every `c ∈ A'` in `D2 c`". -/
def jointEv (N : Finset (Finset S)) (D1 D2 : C → Finset (Finset S)) (A A' : Finset C) :
    Finset (Finset S) :=
  univ.filter (fun F => F ∉ N ∧ (∀ c ∈ A, F ∈ D1 c) ∧ ∀ c ∈ A', F ∈ D2 c)

lemma mem_jointEv {N : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)} {A A' : Finset C}
    {F : Finset S} :
    F ∈ jointEv N D1 D2 A A' ↔ F ∉ N ∧ (∀ c ∈ A, F ∈ D1 c) ∧ ∀ c ∈ A', F ∈ D2 c := by
  unfold jointEv
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma jointEv_anti {N N' : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)}
    {A A' : Finset C} (h : N ⊆ N') : jointEv N' D1 D2 A A' ⊆ jointEv N D1 D2 A A' := by
  intro F hF
  obtain ⟨h1, h2, h3⟩ := mem_jointEv.mp hF
  exact mem_jointEv.mpr ⟨fun h4 => h1 (h h4), h2, h3⟩

end Generic

/-- Two-argument primed convention: value `1` at `(∅, ∅)`. -/
def prime2 (mu : Finset C → Finset C → ℝ) (A A' : Finset C) : ℝ :=
  if A = ∅ ∧ A' = ∅ then 1 else mu A A'

/-- Two-argument primed convention for families: `{∅}` at `(∅, ∅)`. -/
def primeFam2 (E : Finset C → Finset C → Finset (Finset S)) (A A' : Finset C) :
    Finset (Finset S) :=
  if A = ∅ ∧ A' = ∅ then {∅} else E A A'

lemma ne_both_nonempty {A A' : Finset C} (h : ¬ (A = ∅ ∧ A' = ∅)) : (A ∪ A').Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h'
  exact h (Finset.union_eq_empty.mp h')

lemma split_nonempty {A1 A2 : Finset C} (hsub : A2 ⊆ A1) (hne : A1.Nonempty) :
    (A2 ∪ (A1 \ A2)).Nonempty := by
  rw [Finset.union_sdiff_of_subset hsub]
  exact hne

/-- Family for "not `N` and `A ⊆ D1 ∪ D2`" built from a joint family. -/
def wholeFam (E : Finset C → Finset C → Finset (Finset S)) (A : Finset C) : Finset (Finset S) :=
  A.powerset.biUnion (fun A2 => primeFam2 E A2 (A \ A2))

/-- `μ_whole(A) = ∑_{A2 ⊆ A} μ'(A2, A \ A2)`; `μ_whole(∅) = 1`. -/
def wholeMu (mu : Finset C → Finset C → ℝ) (A : Finset C) : ℝ :=
  ∑ A2 ∈ A.powerset, prime2 mu A2 (A \ A2)

section Whole

variable [Fintype S]

lemma wholeFam_covered {N : Finset (Finset S)} {D1 D2 : C → Finset (Finset S)}
    {E : Finset C → Finset C → Finset (Finset S)}
    (h : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → Covered (jointEv N D1 D2 A A') (E A A'))
    (A : Finset C) : Covered (momEv N (fun c => D1 c ∪ D2 c) A) (wholeFam E A) := by
  intro F hF
  obtain ⟨hN, hD⟩ := mem_momEv.mp hF
  have h' : ∀ c ∈ A, F ∈ D1 c ∨ F ∈ D2 c := fun c hc => Finset.mem_union.mp (hD c hc)
  obtain ⟨A2, hA2, h1, h2⟩ := exists_split h'
  have hmem : F ∈ jointEv N D1 D2 A2 (A \ A2) := mem_jointEv.mpr ⟨hN, h1, h2⟩
  have hcov : ∃ G ∈ primeFam2 E A2 (A \ A2), G ⊆ F := by
    unfold primeFam2
    split_ifs with h0
    · exact ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _⟩
    · exact h A2 (A \ A2) Finset.disjoint_sdiff (ne_both_nonempty h0) F hmem
  obtain ⟨G, hG, hGF⟩ := hcov
  exact ⟨G, Finset.mem_biUnion.mpr ⟨A2, hA2, hG⟩, hGF⟩

lemma wholeFam_subset {E : Finset C → Finset C → Finset (Finset S)} {T : Finset S}
    {L : C → Finset S}
    (h : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → ∀ G ∈ E A A', G ⊆ T ∪ A'.biUnion L)
    (A : Finset C) : ∀ G ∈ wholeFam E A, G ⊆ T ∪ A.biUnion L := by
  intro G hG
  obtain ⟨A2, -, hG'⟩ := Finset.mem_biUnion.mp hG
  unfold primeFam2 at hG'
  split_ifs at hG' with h0
  · rw [Finset.mem_singleton.mp hG']
    exact Finset.empty_subset _
  · exact (h A2 (A \ A2) Finset.disjoint_sdiff (ne_both_nonempty h0) G hG').trans
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset))

lemma wholeFam_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {E : Finset C → Finset C → Finset (Finset S)} {mu : Finset C → Finset C → ℝ}
    (h : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (E A A') ≤ mu A A')
    (A : Finset C) : weight w (wholeFam E A) ≤ wholeMu mu A := by
  unfold wholeFam wholeMu
  refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun A2 _ => ?_)
  unfold primeFam2 prime2
  split_ifs with h0
  · exact (weight_singleton_empty w).le
  · exact h A2 (A \ A2) Finset.disjoint_sdiff (ne_both_nonempty h0)

end Whole

/-! ### Disjointness helpers -/

lemma biUnion_disj_of_disj {L : C → Finset S} (hL : ∀ c c', c ≠ c' → Disjoint (L c) (L c'))
    {A A' : Finset C} (h : Disjoint A A') : Disjoint (A.biUnion L) (A'.biUnion L) := by
  rw [Finset.disjoint_biUnion_left]
  intro c hc
  rw [Finset.disjoint_biUnion_right]
  intro c' hc'
  exact hL c c' (fun e => Finset.disjoint_left.mp h hc (by rw [e]; exact hc'))

lemma biUnion_disj_all {L L' : C → Finset S} (h : ∀ c c', Disjoint (L c) (L' c'))
    (A A' : Finset C) : Disjoint (A.biUnion L) (A'.biUnion L') := by
  rw [Finset.disjoint_biUnion_left]
  intro c _
  rw [Finset.disjoint_biUnion_right]
  intro c' _
  exact h c c'

lemma disj_biUnion_of {T : Finset S} {L : C → Finset S} (h : ∀ c, Disjoint T (L c))
    (A : Finset C) : Disjoint T (A.biUnion L) := by
  rw [Finset.disjoint_biUnion_right]
  exact fun c _ => h c

/-! ### One attempt: data and hypotheses -/

/-- The data of one attempt of one check with shared sources. -/
structure ShData (S : Type*) (C : Type*) where
  /-- survivor's region except its latest step; partner's whole region -/
  TA : Finset S
  SB : Finset S
  /-- survivor's latest-step sources at coordinate `c` -/
  SrcL : C → Finset S
  /-- this step's fresh-dirt sources at coordinate `c` -/
  Src : C → Finset S
  /-- region of the partner's-side covers for the coordinate set `A` -/
  U : Finset C → Finset S
  JA : Finset (Finset S)
  JB : Finset (Finset S)
  DAo : C → Finset (Finset S)
  DAl : C → Finset (Finset S)
  DB : C → Finset (Finset S)
  Mc : C → Finset (Finset S)
  f : C → Finset (Finset S)
  EJA : Finset (Finset S)
  EJB : Finset (Finset S)
  EAL : Finset C → Finset C → Finset (Finset S)
  EY : Finset C → Finset (Finset S)
  Ef : Finset C → Finset (Finset S)
  piA : ℝ
  piB : ℝ
  qg : ℝ
  muAL : Finset C → Finset C → ℝ
  muY : Finset C → ℝ

/-- Hypotheses of one attempt. -/
structure ShData.Valid [Fintype S] (d : ShData S C) (w : S → ℝ) : Prop where
  JA_cov : Covered d.JA d.EJA
  JA_sub : ∀ G ∈ d.EJA, G ⊆ d.TA
  JA_wt : weight w d.EJA ≤ d.piA
  JB_cov : Covered d.JB d.EJB
  JB_sub : ∀ G ∈ d.EJB, G ⊆ d.SB
  JB_wt : weight w d.EJB ≤ d.piB
  AL_cov : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
    Covered (jointEv d.JA d.DAo d.DAl A A') (d.EAL A A')
  AL_sub : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
    ∀ G ∈ d.EAL A A', G ⊆ d.TA ∪ A'.biUnion d.SrcL
  AL_wt : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (d.EAL A A') ≤ d.muAL A A'
  Y_cov : ∀ A, A.Nonempty → Covered (momEv d.JB (fun c => d.DB c ∪ d.Mc c) A) (d.EY A)
  Y_sub : ∀ A, A.Nonempty → ∀ G ∈ d.EY A, G ⊆ d.U A
  Y_wt : ∀ A, A.Nonempty → weight w (d.EY A) ≤ d.muY A
  f_cov : ∀ A, A.Nonempty → Covered (momEv ∅ d.f A) (d.Ef A)
  f_sub : ∀ A, A.Nonempty → ∀ G ∈ d.Ef A, G ⊆ A.biUnion d.Src
  f_wt : ∀ A, A.Nonempty → weight w (d.Ef A) ≤ d.qg ^ A.card
  /-- the partner's side avoids the survivor's region except its latest step -/
  dTU : ∀ A, Disjoint d.TA (d.U A)
  /-- the partner's side for `A` uses the survivor's latest-step sources only at `c ∈ A` -/
  dUL : ∀ A A', Disjoint A A' → Disjoint (d.U A) (A'.biUnion d.SrcL)
  /-- the partner's side for `A` avoids this step's fresh-dirt sources outside `A` -/
  dUS : ∀ A A', Disjoint A A' → Disjoint (d.U A) (A'.biUnion d.Src)
  SB_U : ∀ A, d.SB ⊆ d.U A
  U_mono : ∀ A A', A ⊆ A' → d.U A ⊆ d.U A'
  dTS : ∀ c, Disjoint d.TA (d.Src c)
  dLS : ∀ c c', Disjoint (d.SrcL c) (d.Src c')

namespace ShData

variable (d : ShData S C)

/-- The stage-2 event data with `D_A = DAo ∪ DAl`. -/
def ev [Fintype S] : CheckData S C :=
  evData d.JA d.JB (fun c => d.DAo c ∪ d.DAl c) d.DB d.Mc d.f

/-- family for "not `J_A`, `A ⊆ D_A`" -/
def EDA (A : Finset C) : Finset (Finset S) := wholeFam d.EAL A

/-- moment of the whole survivor dirt -/
def muDA (A : Finset C) : ℝ := wholeMu d.muAL A

/-- junk family -/
def EJ [Fintype C] (wmin : ℕ) : Finset (Finset S) :=
  pairFam d.EJA d.EJB ∪
    (powersetCard wmin (univ : Finset C)).biUnion (fun A0 => splitFam d.EDA (primeFam d.EY) A0)

/-- junk weight -/
def junkB [Fintype C] (wmin : ℕ) : ℝ :=
  d.piA * d.piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
    ∑ A2 ∈ A0.powerset, d.muDA A2 * prime d.muY (A0 \ A2)

/-- partner-side factor in the inherited family (with `J_B` for the "only B junk" case) -/
def Zfam (A : Finset C) : Finset (Finset S) := if A = ∅ then {∅} else d.EY A ∪ d.EJB

def zb (A : Finset C) : ℝ := if A = ∅ then 1 else d.muY A + d.piB

/-- inherited family for a nonempty set -/
def inhFam (A1 : Finset C) : Finset (Finset S) :=
  A1.powerset.biUnion (fun A2 => pairFam (d.EAL A2 (A1 \ A2)) (d.Zfam A2)) ∪
    pairFam d.EJA (d.EY A1)

/-- inherited moment `∑_{A2 ⊆ A1} μ_AL(A2, A1 \ A2) z(A2) + π_A μ_Y(A1)` -/
def inh (A1 : Finset C) : ℝ :=
  ∑ A2 ∈ A1.powerset, d.muAL A2 (A1 \ A2) * d.zb A2 + d.piA * d.muY A1

/-- dirt family -/
def ED (A0 : Finset C) : Finset (Finset S) := splitFam (primeFam d.inhFam) (primeFam d.Ef) A0

/-- dirt moment -/
def dirtB (A0 : Finset C) : ℝ := ∑ A1 ∈ A0.powerset, d.qg ^ (A0 \ A1).card * prime d.inh A1

/-- joint family of the delivered (old = inherited, last = fresh) parts -/
def EJt (A A' : Finset C) : Finset (Finset S) := pairFam (primeFam d.inhFam A) (primeFam d.Ef A')

/-- joint moment -/
def jointB (A A' : Finset C) : ℝ := prime d.inh A * d.qg ^ A'.card

/-- region of the inherited family on `A` -/
def Tinh (A : Finset C) : Finset S := d.TA ∪ A.biUnion d.SrcL ∪ d.U A

/-- the "old" region of the output: everything except this step's fresh-dirt sources -/
def Old [Fintype C] : Finset S := d.TA ∪ univ.biUnion d.SrcL ∪ d.U univ

/-- rejection family -/
def ERej [Fintype C] (EB1 : C → Finset (Finset S)) (ERs : Finset (Finset S)) :
    Finset (Finset S) :=
  d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EDA {c}) ∪ (univ.biUnion EB1) ∪ ERs

/-- rejection weight `ν_A + ν_B + ρ_step` -/
def rejB [Fintype C] (muB1 : C → ℝ) (rs : ℝ) : ℝ :=
  d.piA + d.piB + ∑ c, d.muDA {c} + ∑ c, muB1 c + rs

lemma muDA_singleton (c : C) : d.muDA {c} = d.muAL ∅ {c} + d.muAL {c} ∅ := by
  unfold muDA wholeMu prime2
  have hp : ({c} : Finset C).powerset = {∅, {c}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty c).symm]
  simp

end ShData

/-! ### One attempt: the theorems -/

section OneAttempt

variable [Fintype S] {d : ShData S C} {w : S → ℝ}

namespace ShData.Valid

lemma disj_TA_SB (hv : d.Valid w) : Disjoint d.TA d.SB :=
  Finset.disjoint_of_subset_right (hv.SB_U ∅) (hv.dTU ∅)

lemma Z_sub (hv : d.Valid w) (A : Finset C) : ∀ G ∈ d.Zfam A, G ⊆ d.U A := by
  intro G hG
  unfold ShData.Zfam at hG
  split_ifs at hG with h0
  · rw [Finset.mem_singleton.mp hG]
    exact Finset.empty_subset _
  · rcases Finset.mem_union.mp hG with h' | h'
    · exact hv.Y_sub A (Finset.nonempty_iff_ne_empty.mpr h0) G h'
    · exact (hv.JB_sub G h').trans (hv.SB_U A)

lemma Z_wt (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A : Finset C) :
    weight w (d.Zfam A) ≤ d.zb A := by
  unfold ShData.Zfam ShData.zb
  split_ifs with h0
  · exact (weight_singleton_empty w).le
  · exact (L2_weight_union hw _ _).trans
      (add_le_add (hv.Y_wt A (Finset.nonempty_iff_ne_empty.mpr h0)) hv.JB_wt)

lemma Tinh_sub_Old [Fintype C] (hv : d.Valid w) (A : Finset C) : d.Tinh A ⊆ d.Old := by
  unfold ShData.Tinh ShData.Old
  exact Finset.union_subset_union
    (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
    (hv.U_mono A univ (Finset.subset_univ _))

lemma disj_Tinh_Src (hv : d.Valid w) {A A' : Finset C} (h : Disjoint A A') :
    Disjoint (d.Tinh A) (A'.biUnion d.Src) := by
  unfold ShData.Tinh
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
  exact ⟨⟨disj_biUnion_of hv.dTS A', biUnion_disj_all hv.dLS A A'⟩, hv.dUS A A' h⟩

end ShData.Valid

/-- Junk cover. -/
theorem junk_covered [Fintype C] (hv : d.Valid w) (wmin : ℕ) :
    Covered (d.ev.Jout wmin) (d.EJ wmin) := by
  unfold CheckData.Jout ShData.EJ
  refine L2_cover_union (cover_inter hv.JA_cov hv.JB_cov) ?_
  refine covered_biUnion (Ev := fun A0 => univ.filter
    (fun F => F ∉ d.JA ∧ F ∉ d.JB ∧ ∀ c ∈ A0, F ∈ d.ev.DA c ∨ F ∈ d.ev.Y c)) ?_ ?_
  · intro F hF
    obtain ⟨-, ja, jb, A0, hA0, h⟩ := Finset.mem_filter.mp hF
    exact ⟨A0, hA0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ja, jb, h⟩⟩
  · intro A0 _
    refine splitFam_covered (X1 := momEv d.JA (fun c => d.DAo c ∪ d.DAl c))
      (X2 := momEv d.JB (fun c => d.DB c ∪ d.Mc c)) ?_
      (fun A' => wholeFam_covered hv.AL_cov A') (prime_covered hv.Y_cov)
    intro F hF
    obtain ⟨-, ja, jb, h⟩ := Finset.mem_filter.mp hF
    obtain ⟨A', hA', h1, h2⟩ := exists_split h
    exact ⟨A', hA', mem_momEv.mpr ⟨ja, h1⟩, mem_momEv.mpr ⟨jb, h2⟩⟩

theorem junk_subset [Fintype C] (hv : d.Valid w) (wmin : ℕ) :
    ∀ G ∈ d.EJ wmin, G ⊆ d.Old := by
  intro G hG
  unfold ShData.EJ at hG
  have hSB : d.SB ⊆ d.Old := (hv.SB_U univ).trans Finset.subset_union_right
  have hTA : d.TA ⊆ d.Old := Finset.subset_union_left.trans Finset.subset_union_left
  rcases Finset.mem_union.mp hG with h | h
  · exact (pairFam_subset hv.JA_sub hv.JB_sub G h).trans (Finset.union_subset hTA hSB)
  · obtain ⟨A0, -, hG'⟩ := Finset.mem_biUnion.mp h
    refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_) G hG'
    · refine (wholeFam_subset hv.AL_sub A' G hG).trans ?_
      unfold ShData.Old
      exact (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))).trans
        Finset.subset_union_left
    · exact ((prime_subset hv.Y_sub _ G hG).trans
        (hv.U_mono _ univ (Finset.subset_univ _))).trans Finset.subset_union_right

theorem junk_weight [Fintype C] (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (wmin : ℕ) :
    weight w (d.EJ wmin) ≤ d.junkB wmin := by
  unfold ShData.EJ ShData.junkB
  refine (L2_weight_union hw _ _).trans (add_le_add ?_ ?_)
  · exact weight_pairFam_le hw hv.JA_sub hv.JB_sub hv.disj_TA_SB hv.JA_wt hv.JB_wt
  · refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun A0 _ => ?_)
    exact splitFam_weight_le hw (T1 := fun A => d.TA ∪ A.biUnion d.SrcL) (T2 := d.U)
      (wholeFam_subset hv.AL_sub) (prime_subset hv.Y_sub)
      (fun A' _ => Finset.disjoint_union_left.mpr
        ⟨hv.dTU _, (hv.dUL (A0 \ A') A' Finset.sdiff_disjoint).symm⟩)
      (wholeFam_weight hw hv.AL_wt) (prime_weight hv.Y_wt)

/-- Inherited cover: the three cases of the filter rule, with the survivor's dirt split
into an older part (multiplied with the partner's side) and a latest part (carried). -/
theorem inh_covered (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    Covered (momEv ∅ d.ev.inhD A1) (d.inhFam A1) := by
  intro F hF
  have hall : ∀ c ∈ A1, (F ∈ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DB c ∪ d.Mc c) ∨
      (F ∉ d.JA ∧ F ∈ d.JB ∧ F ∈ d.DAo c ∪ d.DAl c) ∨
      (F ∉ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DAo c ∪ d.DAl c ∧ F ∈ d.DB c ∪ d.Mc c) :=
    fun c hc => CheckData.mem_inhD.mp ((mem_momEv.mp hF).2 c hc)
  obtain ⟨c0, hc0⟩ := hne
  unfold ShData.inhFam
  rcases hall c0 hc0 with ⟨ja, jb, -⟩ | ⟨ja, jb, -⟩ | ⟨ja, jb, -, -⟩
  · -- only A junk
    have hFY : F ∈ momEv d.JB (fun c => d.DB c ∪ d.Mc c) A1 := mem_momEv.mpr ⟨jb, fun c hc => by
      rcases hall c hc with h | h | h
      · exact h.2.2
      · exact absurd ja h.1
      · exact absurd ja h.1⟩
    obtain ⟨G, hG, hGF⟩ := cover_inter hv.JA_cov (hv.Y_cov A1 ⟨c0, hc0⟩) F
      (Finset.mem_inter.mpr ⟨ja, hFY⟩)
    exact ⟨G, Finset.mem_union_right _ hG, hGF⟩
  · -- only B junk
    have hD : ∀ c ∈ A1, F ∈ d.DAo c ∨ F ∈ d.DAl c := fun c hc => by
      rcases hall c hc with h | h | h
      · exact absurd h.1 ja
      · exact Finset.mem_union.mp h.2.2
      · exact Finset.mem_union.mp h.2.2.1
    obtain ⟨A2, hA2, h1, h2⟩ := exists_split hD
    have hJ : F ∈ jointEv d.JA d.DAo d.DAl A2 (A1 \ A2) := mem_jointEv.mpr ⟨ja, h1, h2⟩
    obtain ⟨G1, hG1, hG1F⟩ := hv.AL_cov A2 (A1 \ A2) Finset.disjoint_sdiff
      (split_nonempty (Finset.mem_powerset.mp hA2) ⟨c0, hc0⟩) F hJ
    have hZ : ∃ G2 ∈ d.Zfam A2, G2 ⊆ F := by
      unfold ShData.Zfam
      split_ifs with h0
      · exact ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _⟩
      · obtain ⟨G2, hG2, hG2F⟩ := hv.JB_cov F jb
        exact ⟨G2, Finset.mem_union_right _ hG2, hG2F⟩
    obtain ⟨G2, hG2, hG2F⟩ := hZ
    exact ⟨G1 ∪ G2, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨A2, hA2,
      mem_pairFam.mpr ⟨G1, hG1, G2, hG2, rfl⟩⟩), Finset.union_subset hG1F hG2F⟩
  · -- neither junk
    have hD : ∀ c ∈ A1, (F ∈ d.DAo c ∧ F ∈ d.DB c ∪ d.Mc c) ∨ F ∈ d.DAl c := fun c hc => by
      rcases hall c hc with h | h | h
      · exact absurd h.1 ja
      · exact absurd h.2.1 jb
      · rcases Finset.mem_union.mp h.2.2.1 with h' | h'
        · exact Or.inl ⟨h', h.2.2.2⟩
        · exact Or.inr h'
    obtain ⟨A2, hA2, h1, h2⟩ := exists_split hD
    have hJ : F ∈ jointEv d.JA d.DAo d.DAl A2 (A1 \ A2) :=
      mem_jointEv.mpr ⟨ja, fun c hc => (h1 c hc).1, h2⟩
    obtain ⟨G1, hG1, hG1F⟩ := hv.AL_cov A2 (A1 \ A2) Finset.disjoint_sdiff
      (split_nonempty (Finset.mem_powerset.mp hA2) ⟨c0, hc0⟩) F hJ
    have hZ : ∃ G2 ∈ d.Zfam A2, G2 ⊆ F := by
      unfold ShData.Zfam
      split_ifs with h0
      · exact ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _⟩
      · have hFY : F ∈ momEv d.JB (fun c => d.DB c ∪ d.Mc c) A2 :=
          mem_momEv.mpr ⟨jb, fun c hc => (h1 c hc).2⟩
        obtain ⟨G2, hG2, hG2F⟩ := hv.Y_cov A2 (Finset.nonempty_iff_ne_empty.mpr h0) F hFY
        exact ⟨G2, Finset.mem_union_left _ hG2, hG2F⟩
    obtain ⟨G2, hG2, hG2F⟩ := hZ
    exact ⟨G1 ∪ G2, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨A2, hA2,
      mem_pairFam.mpr ⟨G1, hG1, G2, hG2, rfl⟩⟩), Finset.union_subset hG1F hG2F⟩

theorem inh_subset (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    ∀ G ∈ d.inhFam A1, G ⊆ d.Tinh A1 := by
  intro G hG
  unfold ShData.inhFam at hG
  unfold ShData.Tinh
  rcases Finset.mem_union.mp hG with h | h
  · obtain ⟨A2, hA2, hG'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨G1, hG1, G2, hG2, rfl⟩ := mem_pairFam.mp hG'
    have hsub := Finset.mem_powerset.mp hA2
    have e1 := hv.AL_sub A2 (A1 \ A2) Finset.disjoint_sdiff (split_nonempty hsub hne) G1 hG1
    have e2 : G2 ⊆ d.U A1 := (hv.Z_sub A2 G2 hG2).trans (hv.U_mono A2 A1 hsub)
    refine Finset.union_subset ((e1.trans ?_).trans Finset.subset_union_left)
      (e2.trans Finset.subset_union_right)
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)
  · obtain ⟨G1, hG1, G2, hG2, rfl⟩ := mem_pairFam.mp h
    exact Finset.union_subset
      ((hv.JA_sub G1 hG1).trans (Finset.subset_union_left.trans Finset.subset_union_left))
      ((hv.Y_sub A1 hne G2 hG2).trans Finset.subset_union_right)

theorem inh_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    weight w (d.inhFam A1) ≤ d.inh A1 := by
  unfold ShData.inhFam ShData.inh
  refine (L2_weight_union hw _ _).trans (add_le_add ?_ ?_)
  · refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun A2 hA2 => ?_)
    have hU := split_nonempty (Finset.mem_powerset.mp hA2) hne
    exact weight_pairFam_le hw (hv.AL_sub A2 (A1 \ A2) Finset.disjoint_sdiff hU)
      (hv.Z_sub A2)
      (Finset.disjoint_union_left.mpr
        ⟨hv.dTU A2, (hv.dUL A2 (A1 \ A2) Finset.disjoint_sdiff).symm⟩)
      (hv.AL_wt _ _ Finset.disjoint_sdiff hU) (hv.Z_wt hw A2)
  · exact weight_pairFam_le hw hv.JA_sub (hv.Y_sub A1 hne) (hv.dTU A1) hv.JA_wt
      (hv.Y_wt A1 hne)

/-- Dirt cover, strong form ("not `J'`" not needed). -/
theorem dirt_covered_strong (hv : d.Valid w) (A0 : Finset C) :
    Covered (momEv ∅ d.ev.Dout A0) (d.ED A0) := by
  unfold ShData.ED
  refine splitFam_covered (X1 := momEv ∅ d.ev.inhD) (X2 := momEv ∅ d.f) ?_
    (prime_covered fun _ h => inh_covered hv h) (prime_covered hv.f_cov)
  intro F hF
  obtain ⟨-, h⟩ := mem_momEv.mp hF
  have h' : ∀ c ∈ A0, F ∈ d.ev.inhD c ∨ F ∈ d.f c :=
    fun c hc => (Finset.mem_union.mp (h c hc)).symm
  obtain ⟨A', hA', h1, h2⟩ := exists_split h'
  exact ⟨A', hA', mem_momEv.mpr ⟨by simp, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩

theorem dirt_covered [Fintype C] (hv : d.Valid w) (wmin : ℕ) (A0 : Finset C) :
    Covered (momEv (d.ev.Jout wmin) d.ev.Dout A0) (d.ED A0) := by
  refine covered_mono ?_ (dirt_covered_strong hv A0)
  intro F hF
  exact mem_momEv.mpr ⟨by simp, (mem_momEv.mp hF).2⟩

theorem dirt_subset [Fintype C] (hv : d.Valid w) (A0 : Finset C) :
    ∀ G ∈ d.ED A0, G ⊆ d.Old ∪ univ.biUnion d.Src := by
  unfold ShData.ED
  refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
  · exact ((prime_subset (T := d.Tinh) (fun _ h => inh_subset hv h) A' G hG).trans
      (hv.Tinh_sub_Old A')).trans Finset.subset_union_left
  · exact ((prime_subset hv.f_sub (A0 \ A') G hG).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))).trans
      Finset.subset_union_right

theorem dirt_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A0 : Finset C) :
    weight w (d.ED A0) ≤ d.dirtB A0 := by
  unfold ShData.ED ShData.dirtB
  refine (splitFam_weight_le hw (T1 := d.Tinh) (T2 := fun A => A.biUnion d.Src)
    (m1 := prime d.inh) (m2 := fun A => d.qg ^ A.card)
    (prime_subset fun _ h => inh_subset hv h) (prime_subset hv.f_sub)
    (fun A' _ => hv.disj_Tinh_Src Finset.disjoint_sdiff)
    (prime_weight fun _ h => inh_weight hw hv h) (prime_weight_pow hv.f_wt)).trans
    (le_of_eq ?_)
  exact Finset.sum_congr rfl fun A' _ => mul_comm _ _

/-- Joint (inherited, fresh) cover of one attempt: the shape needed by the next check. -/
theorem jointOut_covered [Fintype C] (hv : d.Valid w) (wmin : ℕ) (A A' : Finset C) :
    Covered (jointEv (d.ev.Jout wmin) d.ev.inhD d.f A A') (d.EJt A A') := by
  intro F hF
  obtain ⟨-, h1, h2⟩ := mem_jointEv.mp hF
  exact cover_inter (prime_covered (X := momEv ∅ d.ev.inhD) (fun _ h => inh_covered hv h) A)
    (prime_covered hv.f_cov A') F
    (Finset.mem_inter.mpr ⟨mem_momEv.mpr ⟨by simp, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩)

theorem jointOut_subset [Fintype C] (hv : d.Valid w) (A A' : Finset C) :
    ∀ G ∈ d.EJt A A', G ⊆ d.Old ∪ A'.biUnion d.Src := by
  unfold ShData.EJt
  intro G hG
  obtain ⟨G1, h1, G2, h2, rfl⟩ := mem_pairFam.mp hG
  exact Finset.union_subset_union
    ((prime_subset (T := d.Tinh) (fun _ h => inh_subset hv h) A G1 h1).trans
      (hv.Tinh_sub_Old A))
    (prime_subset hv.f_sub A' G2 h2)

theorem jointOut_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) {A A' : Finset C}
    (h : Disjoint A A') : weight w (d.EJt A A') ≤ d.jointB A A' :=
  weight_pairFam_le hw (prime_subset (T := d.Tinh) (fun _ h => inh_subset hv h) A)
    (prime_subset hv.f_sub A') (hv.disj_Tinh_Src h)
    (prime_weight (fun _ h => inh_weight hw hv h) A) (prime_weight_pow hv.f_wt A')

/-- Rejection cover. Rejection only if a flag is on, a coordinate of `D_A = DAo ∪ DAl` or of
`DB` is dirty (flag off), or a rejecting step event occurs. -/
theorem reject_covered [Fintype C] (hv : d.Valid w) {R Rstep ERs : Finset (Finset S)}
    {EB1 : C → Finset (Finset S)}
    (hacc : ∀ F ∈ R, F ∈ d.JA ∨ F ∈ d.JB ∨ (∃ c, F ∈ d.DAo c ∪ d.DAl c) ∨
      (∃ c, F ∈ d.DB c) ∨ F ∈ Rstep)
    (hB1 : ∀ c, Covered (momEv d.JB d.DB {c}) (EB1 c)) (hs : Covered Rstep ERs) :
    Covered R (d.ERej EB1 ERs) := by
  intro F hF
  have lift : ∀ GG ⊆ d.ERej EB1 ERs, (∃ G ∈ GG, G ⊆ F) → ∃ G ∈ d.ERej EB1 ERs, G ⊆ F :=
    fun GG hGG ⟨G, hG, hGF⟩ => ⟨G, hGG hG, hGF⟩
  have sJA : d.EJA ⊆ d.ERej EB1 ERs := fun G hG => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hG)))
  have sJB : d.EJB ⊆ d.ERej EB1 ERs := fun G hG => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hG)))
  have sDA : ∀ c, d.EDA {c} ⊆ d.ERej EB1 ERs := fun c G hG => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hG⟩)))
  have sB1 : ∀ c, EB1 c ⊆ d.ERej EB1 ERs := fun c G hG => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hG⟩))
  have sRs : ERs ⊆ d.ERej EB1 ERs := fun G hG => Finset.mem_union_right _ hG
  rcases hacc F hF with h | h | ⟨c, h⟩ | ⟨c, h⟩ | h
  · exact lift _ sJA (hv.JA_cov F h)
  · exact lift _ sJB (hv.JB_cov F h)
  · by_cases ja : F ∈ d.JA
    · exact lift _ sJA (hv.JA_cov F ja)
    · have hm : F ∈ momEv d.JA (fun c => d.DAo c ∪ d.DAl c) {c} :=
        mem_momEv.mpr ⟨ja, fun c' hc' => by rw [Finset.mem_singleton.mp hc']; exact h⟩
      exact lift _ (sDA c) (wholeFam_covered hv.AL_cov {c} F hm)
  · by_cases jb : F ∈ d.JB
    · exact lift _ sJB (hv.JB_cov F jb)
    · have hm : F ∈ momEv d.JB d.DB {c} :=
        mem_momEv.mpr ⟨jb, fun c' hc' => by rw [Finset.mem_singleton.mp hc']; exact h⟩
      exact lift _ (sB1 c) (hB1 c F hm)
  · exact lift _ sRs (hs F h)

theorem reject_subset [Fintype C] (hv : d.Valid w) {ERs : Finset (Finset S)} {RS : Finset S}
    {EB1 : C → Finset (Finset S)} (hB1 : ∀ c, ∀ G ∈ EB1 c, G ⊆ d.SB)
    (hs : ∀ G ∈ ERs, G ⊆ RS) : ∀ G ∈ d.ERej EB1 ERs, G ⊆ d.Old ∪ RS := by
  have hSB : d.SB ⊆ d.Old := (hv.SB_U univ).trans Finset.subset_union_right
  have hTL : ∀ c, d.TA ∪ ({c} : Finset C).biUnion d.SrcL ⊆ d.Old := fun c => by
    unfold ShData.Old
    exact (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))).trans
      Finset.subset_union_left
  intro G hG
  unfold ShData.ERej at hG
  rcases Finset.mem_union.mp hG with h | h
  · refine (?_ : G ⊆ d.Old).trans Finset.subset_union_left
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (hv.JA_sub G h).trans (Finset.subset_union_left.trans Finset.subset_union_left)
        · exact (hv.JB_sub G h).trans hSB
      · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
        exact (wholeFam_subset hv.AL_sub {c} G hc).trans (hTL c)
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
      exact (hB1 c G hc).trans hSB
  · exact (hs G h).trans Finset.subset_union_right

theorem reject_weight [Fintype C] (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w)
    {ERs : Finset (Finset S)} {rs : ℝ} {EB1 : C → Finset (Finset S)} {muB1 : C → ℝ}
    (hB1 : ∀ c, weight w (EB1 c) ≤ muB1 c) (hs : weight w ERs ≤ rs) :
    weight w (d.ERej EB1 ERs) ≤ d.rejB muB1 rs := by
  unfold ShData.ERej ShData.rejB
  have h1 := L2_weight_union hw (d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EDA {c}) ∪
    (univ.biUnion EB1)) ERs
  have h2 := L2_weight_union hw (d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EDA {c}))
    (univ.biUnion EB1)
  have h3 := L2_weight_union hw (d.EJA ∪ d.EJB) (univ.biUnion fun c => d.EDA {c})
  have h4 := L2_weight_union hw d.EJA d.EJB
  have h5 : weight w (univ.biUnion fun c => d.EDA {c}) ≤ ∑ c, d.muDA {c} :=
    (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun c _ => wholeFam_weight hw hv.AL_wt {c})
  have h6 : weight w (univ.biUnion EB1) ≤ ∑ c, muB1 c :=
    (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun c _ => hB1 c)
  linarith [hv.JA_wt, hv.JB_wt]

/-! #### Spelled-out one-attempt theorem (S-junk, S-dirt, joint output) -/

/-- One attempt of a check with shared sources. -/
theorem one_attempt [Fintype C] {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (wmin : ℕ) :
    -- junk
    (∃ GG, Covered (d.ev.Jout wmin) GG ∧ (∀ G ∈ GG, G ⊆ d.Old) ∧
      weight w GG ≤ d.junkB wmin ∧ Pr P (d.ev.Jout wmin) ≤ d.junkB wmin) ∧
    -- dirt
    (∀ A0 : Finset C, ∃ GG, Covered (momEv (d.ev.Jout wmin) d.ev.Dout A0) GG ∧
      (∀ G ∈ GG, G ⊆ d.Old ∪ univ.biUnion d.Src) ∧ weight w GG ≤ d.dirtB A0 ∧
      Pr P (momEv (d.ev.Jout wmin) d.ev.Dout A0) ≤ d.dirtB A0) ∧
    -- joint output (old = inherited, last = fresh)
    (∀ A A' : Finset C, Disjoint A A' → ∃ GG,
      Covered (jointEv (d.ev.Jout wmin) d.ev.inhD d.f A A') GG ∧
      (∀ G ∈ GG, G ⊆ d.Old ∪ A'.biUnion d.Src) ∧ weight w GG ≤ d.jointB A A') :=
  ⟨⟨_, junk_covered hv wmin, junk_subset hv wmin, junk_weight hw hv wmin,
      (L1_cover_bound hP hLS (junk_covered hv wmin)).trans (junk_weight hw hv wmin)⟩,
   fun A0 => ⟨_, dirt_covered hv wmin A0, dirt_subset hv A0, dirt_weight hw hv A0,
      (L1_cover_bound hP hLS (dirt_covered hv wmin A0)).trans (dirt_weight hw hv A0)⟩,
   fun A A' h => ⟨_, jointOut_covered hv wmin A A', jointOut_subset hv A A',
      jointOut_weight hw hv h⟩⟩

end OneAttempt

/-! ### The separated form of the hypotheses and the task's formulas

Separate contracts: (A) `not J_A, A ⊆ DAo` covered inside `TA` with weight `≤ μ_A(A)`;
(L) `not J_A, A ⊆ DAl` covered inside `⋃_{c∈A} SrcL c` with weight `≤ q_l^{|A|}`.
With `TA` disjoint from every `SrcL c` they give a joint contract with
`μ_AL(A, A') = μ_A'(A) q_l^{|A'|}`. -/

section Separated

variable [Fintype S]

def sepFam (EA EL : Finset C → Finset (Finset S)) (A A' : Finset C) : Finset (Finset S) :=
  pairFam (primeFam EA A) (primeFam EL A')

def sepMu (muA : Finset C → ℝ) (ql : ℝ) (A A' : Finset C) : ℝ := prime muA A * ql ^ A'.card

theorem sep_covered {JA : Finset (Finset S)} {DAo DAl : C → Finset (Finset S)}
    {EA EL : Finset C → Finset (Finset S)}
    (hA : ∀ A, A.Nonempty → Covered (momEv JA DAo A) (EA A))
    (hL : ∀ A, A.Nonempty → Covered (momEv JA DAl A) (EL A)) (A A' : Finset C) :
    Covered (jointEv JA DAo DAl A A') (sepFam EA EL A A') := by
  intro F hF
  obtain ⟨hj, h1, h2⟩ := mem_jointEv.mp hF
  exact cover_inter (prime_covered hA A) (prime_covered hL A') F
    (Finset.mem_inter.mpr ⟨mem_momEv.mpr ⟨hj, h1⟩, mem_momEv.mpr ⟨hj, h2⟩⟩)

/-- (L) without the junk qualifier implies (L) with it. -/
lemma L_unqualified {JA : Finset (Finset S)} {DAl : C → Finset (Finset S)}
    {EL : Finset C → Finset (Finset S)}
    (hL : ∀ A, A.Nonempty → Covered (momEv ∅ DAl A) (EL A)) :
    ∀ A, A.Nonempty → Covered (momEv JA DAl A) (EL A) :=
  fun A hA => covered_mono (momEv_anti (Finset.empty_subset _)) (hL A hA)

theorem sep_subset {TA : Finset S} {SrcL : C → Finset S} {EA EL : Finset C → Finset (Finset S)}
    (hA : ∀ A, A.Nonempty → ∀ G ∈ EA A, G ⊆ TA)
    (hL : ∀ A, A.Nonempty → ∀ G ∈ EL A, G ⊆ A.biUnion SrcL) (A A' : Finset C) :
    ∀ G ∈ sepFam EA EL A A', G ⊆ TA ∪ A'.biUnion SrcL :=
  pairFam_subset (prime_subset (T := fun _ => TA) hA A) (prime_subset hL A')

theorem sep_weight {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA : Finset S} {SrcL : C → Finset S}
    {EA EL : Finset C → Finset (Finset S)} {muA : Finset C → ℝ} {ql : ℝ}
    (hA : ∀ A, A.Nonempty → ∀ G ∈ EA A, G ⊆ TA)
    (hL : ∀ A, A.Nonempty → ∀ G ∈ EL A, G ⊆ A.biUnion SrcL)
    (hd : ∀ c, Disjoint TA (SrcL c))
    (hAw : ∀ A, A.Nonempty → weight w (EA A) ≤ muA A)
    (hLw : ∀ A, A.Nonempty → weight w (EL A) ≤ ql ^ A.card) (A A' : Finset C) :
    weight w (sepFam EA EL A A') ≤ sepMu muA ql A A' :=
  weight_pairFam_le hw (prime_subset (T := fun _ => TA) hA A) (prime_subset hL A')
    (disj_biUnion_of hd A') (prime_weight hAw A) (prime_weight_pow hLw A')

/-- The task's inherited moment: `inh'(A1) = ∑_{A2 ⊆ A1} q_l^{|A1 \ A2|} inhOld'(A2)`. -/
def inhOld (piA piB : ℝ) (muA muY : Finset C → ℝ) (A : Finset C) : ℝ :=
  muA A * muY A + piB * muA A + piA * muY A

def inhT (piA piB ql : ℝ) (muA muY : Finset C → ℝ) (A1 : Finset C) : ℝ :=
  ∑ A2 ∈ A1.powerset, ql ^ (A1 \ A2).card * prime (inhOld piA piB muA muY) A2

def dirtT (piA piB ql qg : ℝ) (muA muY : Finset C → ℝ) (A0 : Finset C) : ℝ :=
  ∑ A1 ∈ A0.powerset, qg ^ (A0 \ A1).card * prime (inhT piA piB ql muA muY) A1

/-- The task's junk weight: ordered splittings `A0 = Aa ⊔ Al ⊔ Ay` written as
`A2 = Aa ⊔ Al ⊆ A0`, `Ay = A0 \ A2`, `Al = A2 \ Aa`. -/
def junkT [Fintype C] (piA piB ql : ℝ) (muA muY : Finset C → ℝ) (wmin : ℕ) : ℝ :=
  piA * piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C), ∑ A2 ∈ A0.powerset,
    ∑ Aa ∈ A2.powerset, prime muA Aa * ql ^ (A2 \ Aa).card * prime muY (A0 \ A2)

lemma prime2_sepMu (muA : Finset C → ℝ) (ql : ℝ) (A A' : Finset C) :
    prime2 (sepMu muA ql) A A' = sepMu muA ql A A' := by
  unfold prime2 sepMu
  split_ifs with h
  · rw [h.1, h.2]; simp [prime]
  · rfl

/-- S-junk in the task's form: exact equality, no sign hypotheses. -/
theorem junkB_sep [Fintype C] (d : ShData S C) {muA : Finset C → ℝ} {ql : ℝ}
    (hmu : d.muAL = sepMu muA ql) (wmin : ℕ) :
    d.junkB wmin = junkT d.piA d.piB ql muA d.muY wmin := by
  unfold ShData.junkB junkT ShData.muDA wholeMu
  rw [hmu]
  congr 1
  refine Finset.sum_congr rfl fun A0 _ => Finset.sum_congr rfl fun A2 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Aa _ => ?_
  rw [prime2_sepMu]
  rfl

/-- The sharper inherited moment is at most the task's (needs signs). -/
theorem inh_le_inhT (d : ShData S C) {muA : Finset C → ℝ} {ql : ℝ}
    (hmu : d.muAL = sepMu muA ql) (hql : 0 ≤ ql) (hpA : 0 ≤ d.piA)
    (hY : ∀ A, A.Nonempty → 0 ≤ d.muY A) {A1 : Finset C} (hne : A1.Nonempty) :
    d.inh A1 ≤ inhT d.piA d.piB ql muA d.muY A1 := by
  unfold ShData.inh inhT
  rw [hmu]
  set X : Finset C → ℝ := fun A2 => if A2 = ∅ then 0 else ql ^ (A1 \ A2).card * (d.piA * d.muY A2)
  have hterm : ∀ A2 ∈ A1.powerset, ql ^ (A1 \ A2).card *
      prime (inhOld d.piA d.piB muA d.muY) A2 =
      sepMu muA ql A2 (A1 \ A2) * d.zb A2 + X A2 := by
    intro A2 _
    simp only [X, sepMu, ShData.zb, prime, inhOld]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hX0 : ∀ A2 ∈ A1.powerset, 0 ≤ X A2 := by
    intro A2 _
    simp only [X]
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg hql _)
        (mul_nonneg hpA (hY A2 (Finset.nonempty_iff_ne_empty.mpr h0)))
  have hX1 : X A1 = d.piA * d.muY A1 := by
    simp only [X, Finset.nonempty_iff_ne_empty.mp hne, if_false, Finset.sdiff_self,
      Finset.card_empty, pow_zero, one_mul]
  have hle : X A1 ≤ ∑ A2 ∈ A1.powerset, X A2 :=
    Finset.single_le_sum hX0 (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  linarith

/-- S-dirt in the task's form (needs `q_l, q_g, π_A, μ_Y ≥ 0`). -/
theorem dirtB_le_dirtT (d : ShData S C) {muA : Finset C → ℝ} {ql : ℝ}
    (hmu : d.muAL = sepMu muA ql) (hql : 0 ≤ ql) (hqg : 0 ≤ d.qg) (hpA : 0 ≤ d.piA)
    (hY : ∀ A, A.Nonempty → 0 ≤ d.muY A) (A0 : Finset C) :
    d.dirtB A0 ≤ dirtT d.piA d.piB ql d.qg muA d.muY A0 := by
  unfold ShData.dirtB dirtT
  refine Finset.sum_le_sum fun A1 _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hqg _)
  unfold prime
  split_ifs with h0
  · exact le_rfl
  · exact inh_le_inhT d hmu hql hpA hY (Finset.nonempty_iff_ne_empty.mpr h0)

/-- The task's one-attempt statement, with separate (A) and (L) contracts. -/
theorem one_attempt_sep [Fintype C] {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F)
    {w : S → ℝ} (hLS : LS P w) (hw : ∀ s, 0 ≤ w s) {d : ShData S C} (hv : d.Valid w)
    {muA : Finset C → ℝ} {ql : ℝ} (hmu : d.muAL = sepMu muA ql) (hql : 0 ≤ ql)
    (hqg : 0 ≤ d.qg) (hpA : 0 ≤ d.piA) (hY : ∀ A, A.Nonempty → 0 ≤ d.muY A) (wmin : ℕ) :
    (∃ GG, Covered (d.ev.Jout wmin) GG ∧ (∀ G ∈ GG, G ⊆ d.Old) ∧
      weight w GG ≤ junkT d.piA d.piB ql muA d.muY wmin) ∧
    (∀ A0 : Finset C, ∃ GG, Covered (momEv (d.ev.Jout wmin) d.ev.Dout A0) GG ∧
      (∀ G ∈ GG, G ⊆ d.Old ∪ univ.biUnion d.Src) ∧
      weight w GG ≤ dirtT d.piA d.piB ql d.qg muA d.muY A0 ∧
      Pr P (momEv (d.ev.Jout wmin) d.ev.Dout A0) ≤ dirtT d.piA d.piB ql d.qg muA d.muY A0) := by
  obtain ⟨⟨GJ, c1, s1, w1, -⟩, hD, -⟩ := one_attempt hP hLS hw hv wmin
  refine ⟨⟨GJ, c1, s1, (junkB_sep d hmu wmin) ▸ w1⟩, fun A0 => ?_⟩
  obtain ⟨GD, c2, s2, w2, p2⟩ := hD A0
  have h := dirtB_le_dirtT d hmu hql hqg hpA hY A0
  exact ⟨GD, c2, s2, w2.trans h, p2.trans h⟩

end Separated

end Shared

#print axioms Shared.junk_covered
#print axioms Shared.inh_covered
#print axioms Shared.one_attempt
#print axioms Shared.one_attempt_sep
#print axioms Shared.junkB_sep
#print axioms Shared.dirtB_le_dirtT
#print axioms Shared.reject_covered
#print axioms Shared.reject_weight

end FTQC
