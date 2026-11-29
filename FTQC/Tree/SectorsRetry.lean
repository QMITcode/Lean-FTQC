/-
Stage 3, part S1: the other (unchecked) sector through retries, both sectors of the same
delivered attempt, and the contract-level form of one check with retries (the induction step
used by the tree theorem in `TreeInduction.lean`).

Built on CoverAlgebra (stage 1) and FilterCalculus (stage 2), both unchanged.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus

namespace FTQC

open Finset

namespace Stage3

open CoverAlgebra FilterCalculus

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### S1a. Other sector through retries (generic rejection cover) -/

section Other

variable [Fintype S]

/-- Other sector, `K` attempts. The rejection events `R k` are covered by families `RR k`
inside the attempt's sources with weight `≤ ρ` (in the two-sector theorem these are the
rejection covers of the CHECKED sector). Then the delivered block satisfies, in the other
sector, the contract with junk weight `cJ/(1-ρ)` (`cJ ≥ π_A + π_B`) and moments
`cD A0/(1-ρ)` (`cD ≥` the one-attempt bound `dirtBoundO`). -/
theorem O_retry {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (d : ℕ → CheckData S C) (K : ℕ)
    (hv : ∀ k < K, (d k).Valid w)
    (hdis : ∀ i j, i < j → j < K → Disjoint (d i).Att (d j).Att)
    {R RR : ℕ → Finset (Finset S)} {rho cJ : ℝ} {cD : Finset C → ℝ}
    (hRc : ∀ k < K, Covered (R k) (RR k)) (hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ (d k).Att)
    (hRw : ∀ k < K, weight w (RR k) ≤ rho) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hcJ : ∀ k < K, (d k).piA + (d k).piB ≤ cJ) (hcJ0 : 0 ≤ cJ)
    (hcD : ∀ k < K, ∀ A0, (d k).dirtBoundO A0 ≤ cD A0) (hcD0 : ∀ A0, 0 ≤ cD A0) :
    (∃ GG : Finset (Finset S),
      Covered (deliv R (fun k => (d k).JA ∪ (d k).JB) K) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (d k).Att) ∧
      weight w GG ≤ cJ / (1 - rho)) ∧
    (∀ A0 : Finset C, A0.Nonempty → ∃ GG : Finset (Finset S),
      Covered (momEv (deliv R (fun k => (d k).JA ∪ (d k).JB) K)
        (fun c => deliv R (fun k => (d k).DoutO c) K) A0) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (d k).Att) ∧
      weight w GG ≤ cD A0 / (1 - rho)) := by
  have junk := M5_generic hP hLS hw (R := R) (Ev := fun k => (d k).JA ∪ (d k).JB)
    (RR := RR) (EE := fun k => (d k).EJA ∪ (d k).EJB)
    (A := fun k => (d k).Att) K hRc (fun k hk => O_junk_covered (hv k hk)) hRsub
    (fun k hk G hG => by
      rcases Finset.mem_union.mp hG with h | h
      · exact ((hv k hk).JA_sub G h).trans (d k).SA_sub
      · exact ((hv k hk).JB_sub G h).trans (d k).SB_sub)
    hdis hRw (fun k hk => (O_junk_weight hw (hv k hk)).trans (hcJ k hk)) hrho0 hrho1 hcJ0
  have dirt := fun A0 : Finset C => M5_generic hP hLS hw (R := R)
    (Ev := fun k => momEv ((d k).JA ∪ (d k).JB) (d k).DoutO A0)
    (RR := RR) (EE := fun k => (d k).EDO A0)
    (A := fun k => (d k).Att) K hRc (fun k hk => O_dirt_covered (hv k hk) A0) hRsub
    (fun k hk => O_dirt_support (hv k hk) A0) hdis hRw
    (fun k hk => (O_dirt_weight hw (hv k hk) A0).trans (hcD k hk A0)) hrho0 hrho1 (hcD0 A0)
  refine ⟨⟨_, covered_mono (deliv_subset_firstAccept (R := R)
      (Ev := fun k => (d k).JA ∪ (d k).JB) (K := K)) junk.1, junk.2.1, junk.2.2.1⟩,
    fun A0 hne => ⟨_, covered_mono (deliv_mom_subset (R := R)
      (J := fun k => (d k).JA ∪ (d k).JB) (D := fun k => (d k).DoutO) (K := K) hne)
      (dirt A0).1, (dirt A0).2.1, (dirt A0).2.2.1⟩⟩

/-! ### S1b. Both sectors of the same delivered attempt -/

/-- Both sectors, `K` attempts. `dx k` is the data of attempt `k` in the checked sector,
`dz k` in the other sector; they live on the same sources (`hatt`). Rejection is decided by
the checked sector (`hacc` only mentions `dx`), and the same rejection cover is used for
both sectors. The delivered attempt is the same for both sectors, because both delivered
events are formed with the same rejection events `R` (the `deliv R _ K` construction).
Conclusion: the M5 contract (with `Pr`) in the checked sector, and the contract with junk
weight `cJO/(1-ρ)` and moments `cDO/(1-ρ)` in the other sector, all on `⋃_k Att k`. -/
theorem both_retry [Fintype C] {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    (dx dz : ℕ → CheckData S C) (wmin K : ℕ)
    (hvx : ∀ k < K, (dx k).Valid w) (hvz : ∀ k < K, (dz k).Valid w)
    (hatt : ∀ k < K, (dz k).Att = (dx k).Att)
    (hdis : ∀ i j, i < j → j < K → Disjoint (dx i).Att (dx j).Att)
    {R Rstep ERstep : ℕ → Finset (Finset S)} {rhoStep rho cJ cJO : ℝ}
    {cD cDO : Finset C → ℝ}
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ (dx k).JA ∨ F ∈ (dx k).JB ∨ (∃ c, F ∈ (dx k).DA c) ∨
      (∃ c, F ∈ (dx k).DB c) ∨ F ∈ Rstep k)
    (hstep_cov : ∀ k < K, Covered (Rstep k) (ERstep k))
    (hstep_sub : ∀ k < K, ∀ G ∈ ERstep k, G ⊆ (dx k).St)
    (hstep_wt : ∀ k < K, weight w (ERstep k) ≤ rhoStep)
    (hrho : ∀ k < K, (dx k).rejBound rhoStep ≤ rho) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hcJ : ∀ k < K, (dx k).junkBound wmin ≤ cJ) (hcJ0 : 0 ≤ cJ)
    (hcD : ∀ k < K, ∀ A0, (dx k).dirtBound A0 ≤ cD A0) (hcD0 : ∀ A0, 0 ≤ cD A0)
    (hcJO : ∀ k < K, (dz k).piA + (dz k).piB ≤ cJO) (hcJO0 : 0 ≤ cJO)
    (hcDO : ∀ k < K, ∀ A0, (dz k).dirtBoundO A0 ≤ cDO A0) (hcDO0 : ∀ A0, 0 ≤ cDO A0) :
    -- checked sector
    ((∃ GG : Finset (Finset S),
      Covered (deliv R (fun k => (dx k).Jout wmin) K) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (dx k).Att) ∧
      weight w GG ≤ cJ / (1 - rho)) ∧
    (∀ A0 : Finset C, A0.Nonempty → ∃ GG : Finset (Finset S),
      Covered (momEv (deliv R (fun k => (dx k).Jout wmin) K)
        (fun c => deliv R (fun k => (dx k).Dout c) K) A0) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (dx k).Att) ∧
      weight w GG ≤ cD A0 / (1 - rho)) ∧
    Pr P (deliv R (fun k => (dx k).Jout wmin) K) ≤ cJ / (1 - rho) ∧
    (∀ A0 : Finset C, A0.Nonempty →
      Pr P (momEv (deliv R (fun k => (dx k).Jout wmin) K)
        (fun c => deliv R (fun k => (dx k).Dout c) K) A0) ≤ cD A0 / (1 - rho))) ∧
    -- other sector, same delivered attempt
    ((∃ GG : Finset (Finset S),
      Covered (deliv R (fun k => (dz k).JA ∪ (dz k).JB) K) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (dx k).Att) ∧
      weight w GG ≤ cJO / (1 - rho)) ∧
    (∀ A0 : Finset C, A0.Nonempty → ∃ GG : Finset (Finset S),
      Covered (momEv (deliv R (fun k => (dz k).JA ∪ (dz k).JB) K)
        (fun c => deliv R (fun k => (dz k).DoutO c) K) A0) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (dx k).Att) ∧
      weight w GG ≤ cDO A0 / (1 - rho))) := by
  refine ⟨M5_check hP hLS hw dx wmin K hvx hdis hacc hstep_cov hstep_sub hstep_wt hrho hrho0
    hrho1 hcJ hcJ0 hcD hcD0, ?_⟩
  have hU : ((Finset.range K).biUnion fun k => (dz k).Att) =
      (Finset.range K).biUnion fun k => (dx k).Att :=
    Finset.biUnion_congr rfl fun k hk => hatt k (Finset.mem_range.mp hk)
  have hdisz : ∀ i j, i < j → j < K → Disjoint (dz i).Att (dz j).Att := by
    intro i j hij hj
    rw [hatt i (hij.trans hj), hatt j hj]
    exact hdis i j hij hj
  have o := O_retry hP hLS hw dz K hvz hdisz (R := R)
    (RR := fun k => (dx k).ERej (ERstep k))
    (fun k hk => reject_covered (hvx k hk) (hacc k hk) (hstep_cov k hk))
    (fun k hk G hG => by rw [hatt k hk]; exact reject_subset (hvx k hk) (hstep_sub k hk) G hG)
    (fun k hk => (reject_weight hw (hvx k hk) (hstep_wt k hk)).trans (hrho k hk))
    hrho0 hrho1 hcJO hcJO0 hcDO hcDO0
  rw [hU] at o
  exact o

end Other

/-! ### Contracts as propositions, and building `CheckData` from them -/

section Contracts

variable [Fintype S]

/-- A (one-sector) contract of a block with junk flag `J` and dirty sets `D`, on sources `T`:
`J` is covered inside `T` with weight `≤ π`, and for every nonempty `A`, "not `J` and
`A ⊆ D`" is covered inside `T` with weight `≤ μ(A)`. -/
def Contract (w : S → ℝ) (T : Finset S) (J : Finset (Finset S)) (D : C → Finset (Finset S))
    (pi : ℝ) (mu : Finset C → ℝ) : Prop :=
  (∃ E : Finset (Finset S), Covered J E ∧ (∀ G ∈ E, G ⊆ T) ∧ weight w E ≤ pi) ∧
  ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
    Covered (momEv J D A) E ∧ (∀ G ∈ E, G ⊆ T) ∧ weight w E ≤ mu A

/-- A single-mode step contract with locality: for nonempty `A`, "`A ⊆ M`" is covered inside
the step sources of the coordinates of `A`, with weight `≤ q^|A|`. -/
def StepContract (w : S → ℝ) (Src : C → Finset S) (M : C → Finset (Finset S)) (q : ℝ) :
    Prop :=
  ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
    Covered (momEv ∅ M A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧ weight w E ≤ q ^ A.card

omit [DecidableEq C] in
lemma Contract.mono_src {w : S → ℝ} {T T' : Finset S} {J : Finset (Finset S)}
    {D : C → Finset (Finset S)} {pi : ℝ} {mu : Finset C → ℝ} (h : T ⊆ T')
    (hc : Contract w T J D pi mu) : Contract w T' J D pi mu :=
  ⟨let ⟨E, h1, h2, h3⟩ := hc.1; ⟨E, h1, fun G hG => (h2 G hG).trans h, h3⟩,
   fun A hA => let ⟨E, h1, h2, h3⟩ := hc.2 A hA; ⟨E, h1, fun G hG => (h2 G hG).trans h, h3⟩⟩

/-- A chosen witness (noncomputable), `∅` if there is none. -/
noncomputable def pick (p : Finset (Finset S) → Prop) : Finset (Finset S) := by
  classical exact if h : ∃ E, p E then h.choose else ∅

omit [DecidableEq S] in
lemma pick_spec {p : Finset (Finset S) → Prop} (h : ∃ E, p E) : p (pick p) := by
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

/-- Event-only check data (families empty, numbers zero); only the events matter for
`Jout`, `Dout`, `DoutO`. Used to STATE the delivered events. -/
def evData (JA JB : Finset (Finset S)) (DA DB Mc f : C → Finset (Finset S)) :
    CheckData S C where
  SA := ∅
  SB := ∅
  St := ∅
  Src := fun _ => ∅
  JA := JA
  JB := JB
  DA := DA
  DB := DB
  Mc := Mc
  f := f
  EJA := ∅
  EJB := ∅
  EA := fun _ => ∅
  EB := fun _ => ∅
  EM := fun _ => ∅
  Ef := fun _ => ∅
  piA := 0
  piB := 0
  qm := 0
  qg := 0
  muA := fun _ => 0
  muB := fun _ => 0

/-- Check data whose families are chosen from contracts. -/
noncomputable def mkData (w : S → ℝ) (SA SB St : Finset S) (Src : C → Finset S)
    (JA JB : Finset (Finset S)) (DA DB Mc f : C → Finset (Finset S))
    (piA piB qm qg : ℝ) (muA muB : Finset C → ℝ) : CheckData S C where
  SA := SA
  SB := SB
  St := St
  Src := Src
  JA := JA
  JB := JB
  DA := DA
  DB := DB
  Mc := Mc
  f := f
  EJA := pick fun E => Covered JA E ∧ (∀ G ∈ E, G ⊆ SA) ∧ weight w E ≤ piA
  EJB := pick fun E => Covered JB E ∧ (∀ G ∈ E, G ⊆ SB) ∧ weight w E ≤ piB
  EA := fun A => pick fun E => Covered (momEv JA DA A) E ∧ (∀ G ∈ E, G ⊆ SA) ∧
    weight w E ≤ muA A
  EB := fun A => pick fun E => Covered (momEv JB DB A) E ∧ (∀ G ∈ E, G ⊆ SB) ∧
    weight w E ≤ muB A
  EM := fun A => pick fun E => Covered (momEv ∅ Mc A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧
    weight w E ≤ qm ^ A.card
  Ef := fun A => pick fun E => Covered (momEv ∅ f A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion Src) ∧
    weight w E ≤ qg ^ A.card
  piA := piA
  piB := piB
  qm := qm
  qg := qg
  muA := muA
  muB := muB

omit [DecidableEq C] in
lemma mkData_valid {w : S → ℝ} {SA SB St : Finset S} {Src : C → Finset S}
    {JA JB : Finset (Finset S)} {DA DB Mc f : C → Finset (Finset S)}
    {piA piB qm qg : ℝ} {muA muB : Finset C → ℝ}
    (hAB : Disjoint SA SB) (hAt : Disjoint SA St) (hBt : Disjoint SB St)
    (hsrc : ∀ c, Src c ⊆ St) (hsd : ∀ c c', c ≠ c' → Disjoint (Src c) (Src c'))
    (hA : Contract w SA JA DA piA muA) (hB : Contract w SB JB DB piB muB)
    (hM : StepContract w Src Mc qm) (hf : StepContract w Src f qg) :
    (mkData w SA SB St Src JA JB DA DB Mc f piA piB qm qg muA muB).Valid w where
  disjAB := hAB
  disjAt := hAt
  disjBt := hBt
  src_sub := hsrc
  src_disj := hsd
  JA_cov := (pick_spec hA.1).1
  JA_sub := (pick_spec hA.1).2.1
  JA_wt := (pick_spec hA.1).2.2
  JB_cov := (pick_spec hB.1).1
  JB_sub := (pick_spec hB.1).2.1
  JB_wt := (pick_spec hB.1).2.2
  DA_cov := fun A h => (pick_spec (hA.2 A h)).1
  DA_sub := fun A h => (pick_spec (hA.2 A h)).2.1
  DA_wt := fun A h => (pick_spec (hA.2 A h)).2.2
  DB_cov := fun A h => (pick_spec (hB.2 A h)).1
  DB_sub := fun A h => (pick_spec (hB.2 A h)).2.1
  DB_wt := fun A h => (pick_spec (hB.2 A h)).2.2
  M_cov := fun A h => (pick_spec (hM A h)).1
  M_sub := fun A h => (pick_spec (hM A h)).2.1
  M_wt := fun A h => (pick_spec (hM A h)).2.2
  f_cov := fun A h => (pick_spec (hf A h)).1
  f_sub := fun A h => (pick_spec (hf A h)).2.1
  f_wt := fun A h => (pick_spec (hf A h)).2.2

end Contracts

/-! ### The numbers of one check (functions of the input numbers only) -/

section Numbers

/-- `μ_Y(A) = ∑_{A2 ⊆ A} μ'(A2) q^{|A \ A2|}` (also the other sector's `μ_{B∪f}`). -/
def muYn (mu : Finset C → ℝ) (q : ℝ) (A : Finset C) : ℝ :=
  ∑ A2 ∈ A.powerset, prime mu A2 * q ^ (A \ A2).card

/-- checked sector, junk weight of one attempt -/
def junkN [Fintype C] (piA piB : ℝ) (muA muB : Finset C → ℝ) (qm : ℝ) (wmin : ℕ) : ℝ :=
  piA * piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
    ∑ A2 ∈ A0.powerset, prime muA A2 * muYn muB qm (A0 \ A2)

/-- checked sector, inherited moment -/
def inhN (piA piB : ℝ) (muA muB : Finset C → ℝ) (qm : ℝ) (A1 : Finset C) : ℝ :=
  muA A1 * muYn muB qm A1 + piB * muA A1 + piA * muYn muB qm A1

/-- checked sector, dirt moment of one attempt -/
def dirtN (piA piB : ℝ) (muA muB : Finset C → ℝ) (qm qg : ℝ) (A0 : Finset C) : ℝ :=
  ∑ A1 ∈ A0.powerset, qg ^ (A0 \ A1).card * prime (inhN piA piB muA muB qm) A1

/-- other sector, dirt moment of one attempt -/
def dirtON (muA muB : Finset C → ℝ) (qg : ℝ) (A0 : Finset C) : ℝ :=
  ∑ A1 ∈ A0.powerset, prime muA A1 * muYn muB qg (A0 \ A1)

/-- rejection weight `ν_A + ν_B + ρ_step` -/
def rhoN [Fintype C] (piA piB : ℝ) (muA muB : Finset C → ℝ) (rhoStep : ℝ) : ℝ :=
  piA + piB + ∑ c, muA {c} + ∑ c, muB {c} + rhoStep

lemma prime_nonneg {mu : Finset C → ℝ} (h : ∀ A, 0 ≤ mu A) (A : Finset C) :
    0 ≤ prime mu A := by
  unfold prime; split_ifs
  · exact zero_le_one
  · exact h A

lemma muYn_nonneg {mu : Finset C → ℝ} {q : ℝ} (h : ∀ A, 0 ≤ mu A) (hq : 0 ≤ q)
    (A : Finset C) : 0 ≤ muYn mu q A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (prime_nonneg h _) (pow_nonneg hq _)

lemma junkN_nonneg [Fintype C] {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm : ℝ} (wmin : ℕ)
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A, 0 ≤ muA A) (hB : ∀ A, 0 ≤ muB A)
    (hq : 0 ≤ qm) : 0 ≤ junkN piA piB muA muB qm wmin :=
  add_nonneg (mul_nonneg hpA hpB) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (prime_nonneg hA _) (muYn_nonneg hB hq _))

lemma dirtN_nonneg {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm qg : ℝ}
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A, 0 ≤ muA A) (hB : ∀ A, 0 ≤ muB A)
    (hq : 0 ≤ qm) (hg : 0 ≤ qg) (A0 : Finset C) : 0 ≤ dirtN piA piB muA muB qm qg A0 := by
  refine Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hg _) (prime_nonneg ?_ _)
  intro A
  unfold inhN
  have h1 := muYn_nonneg hB hq A
  have h2 := hA A
  exact add_nonneg (add_nonneg (mul_nonneg h2 h1) (mul_nonneg hpB h2)) (mul_nonneg hpA h1)

lemma dirtON_nonneg {muA muB : Finset C → ℝ} {qg : ℝ} (hA : ∀ A, 0 ≤ muA A)
    (hB : ∀ A, 0 ≤ muB A) (hg : 0 ≤ qg) (A0 : Finset C) : 0 ≤ dirtON muA muB qg A0 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (prime_nonneg hA _) (muYn_nonneg hB hg _)

omit [DecidableEq C] in
lemma rhoN_nonneg [Fintype C] {piA piB : ℝ} {muA muB : Finset C → ℝ} {rhoStep : ℝ}
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hA : ∀ A, 0 ≤ muA A) (hB : ∀ A, 0 ≤ muB A)
    (hr : 0 ≤ rhoStep) : 0 ≤ rhoN piA piB muA muB rhoStep := by
  unfold rhoN
  have h1 : 0 ≤ ∑ c, muA {c} := Finset.sum_nonneg fun _ _ => hA _
  have h2 : 0 ≤ ∑ c, muB {c} := Finset.sum_nonneg fun _ _ => hB _
  linarith

end Numbers

/-! ### S1c. One check with retries, both sectors, at the level of contracts -/

section CheckContract

variable [Fintype S] [Fintype C]

/-- The induction step of the tree theorem.

Attempt `k < K` has a survivor block (events `JA k s`, `DA k s`, for both sectors
`s : Bool`) on sources `SA k`, a partner block (`JB k s`, `DB k s`) on `SB k`, and a step on
`St k` with coordinate sources `Src k c`, step dirt `Mc k` (checked sector only), fresh dirt
`f k s` per sector, and a rejecting step event `Rstep k`. Sector `x` is checked. The input
contract numbers `piA s, muA s, piB s, muB s` and the step numbers are the same for all
attempts (the attempts use fresh copies of the same subtrees).

Conclusion: the delivered block satisfies the contract in the checked sector `x` with
`junkN/(1-ρ)`, `dirtN/(1-ρ)`, and in every other sector `s ≠ x` with
`(π_A s + π_B s)/(1-ρ)`, `dirtON/(1-ρ)`, all on `⋃_{k<K} (SA k ∪ SB k ∪ St k)`, where
`ρ = rhoN` of the checked sector. -/
theorem check_contract {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (x : Bool) (wmin K : ℕ)
    (SA SB St : ℕ → Finset S) (Src : ℕ → C → Finset S)
    (JA JB : ℕ → Bool → Finset (Finset S)) (DA DB : ℕ → Bool → C → Finset (Finset S))
    (Mc : ℕ → C → Finset (Finset S)) (f : ℕ → Bool → C → Finset (Finset S))
    (R Rstep : ℕ → Finset (Finset S))
    (piA piB : Bool → ℝ) (muA muB : Bool → Finset C → ℝ) (qm : ℝ) (qg : Bool → ℝ)
    (rhoStep : ℝ)
    (hA : ∀ k < K, ∀ s, Contract w (SA k) (JA k s) (DA k s) (piA s) (muA s))
    (hB : ∀ k < K, ∀ s, Contract w (SB k) (JB k s) (DB k s) (piB s) (muB s))
    (hM : ∀ k < K, StepContract w (Src k) (Mc k) qm)
    (hf : ∀ k < K, ∀ s, StepContract w (Src k) (f k s) (qg s))
    (hAB : ∀ k < K, Disjoint (SA k) (SB k)) (hAt : ∀ k < K, Disjoint (SA k) (St k))
    (hBt : ∀ k < K, Disjoint (SB k) (St k))
    (hsrc : ∀ k < K, ∀ c, Src k c ⊆ St k)
    (hsd : ∀ k < K, ∀ c c', c ≠ c' → Disjoint (Src k c) (Src k c'))
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (SA i ∪ SB i ∪ St i) (SA j ∪ SB j ∪ St j))
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St k) ∧
      weight w E ≤ rhoStep)
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ JA k x ∨ F ∈ JB k x ∨ (∃ c, F ∈ DA k x c) ∨
      (∃ c, F ∈ DB k x c) ∨ F ∈ Rstep k)
    (hpA : ∀ s, 0 ≤ piA s) (hpB : ∀ s, 0 ≤ piB s) (hmA : ∀ s A, 0 ≤ muA s A)
    (hmB : ∀ s A, 0 ≤ muB s A) (hqm : 0 ≤ qm) (hqg : ∀ s, 0 ≤ qg s) (hr : 0 ≤ rhoStep)
    (hrho1 : rhoN (piA x) (piB x) (muA x) (muB x) rhoStep < 1) :
    Contract w ((Finset.range K).biUnion fun k => SA k ∪ SB k ∪ St k)
      (deliv R (fun k => (evData (JA k x) (JB k x) (DA k x) (DB k x) (Mc k) (f k x)).Jout wmin) K)
      (fun c => deliv R (fun k =>
        (evData (JA k x) (JB k x) (DA k x) (DB k x) (Mc k) (f k x)).Dout c) K)
      (junkN (piA x) (piB x) (muA x) (muB x) qm wmin /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep))
      (fun A => dirtN (piA x) (piB x) (muA x) (muB x) qm (qg x) A /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep)) ∧
    ∀ s, s ≠ x →
    Contract w ((Finset.range K).biUnion fun k => SA k ∪ SB k ∪ St k)
      (deliv R (fun k => JA k s ∪ JB k s) K)
      (fun c => deliv R (fun k =>
        (evData (JA k s) (JB k s) (DA k s) (DB k s) (Mc k) (f k s)).DoutO c) K)
      ((piA s + piB s) / (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep))
      (fun A => dirtON (muA s) (muB s) (qg s) A /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep)) := by
  classical
  -- the per-attempt data, sector `s`
  let dd : Bool → ℕ → CheckData S C := fun s k =>
    mkData w (SA k) (SB k) (St k) (Src k) (JA k s) (JB k s) (DA k s) (DB k s) (Mc k) (f k s)
      (piA s) (piB s) qm (qg s) (muA s) (muB s)
  have hv : ∀ s, ∀ k < K, (dd s k).Valid w := fun s k hk =>
    mkData_valid (hAB k hk) (hAt k hk) (hBt k hk) (hsrc k hk) (hsd k hk) (hA k hk s)
      (hB k hk s) (hM k hk) (hf k hk s)
  have hrho0 := rhoN_nonneg (hpA x) (hpB x) (hmA x) (hmB x) hr
  let ER : ℕ → Finset (Finset S) := fun k =>
    pick fun E => Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St k) ∧ weight w E ≤ rhoStep
  have hERc' : ∀ k < K, Covered (Rstep k) (ER k) := fun k hk => (pick_spec (hRs k hk)).1
  have hERs' : ∀ k < K, ∀ G ∈ ER k, G ⊆ (dd x k).St := fun k hk =>
    (pick_spec (hRs k hk)).2.1
  have hERw' : ∀ k < K, weight w (ER k) ≤ rhoStep := fun k hk => (pick_spec (hRs k hk)).2.2
  have hLS0 : LS (fun _ => (0 : ℝ)) w := by
    intro G
    simp only [Pr, Finset.sum_const_zero]
    exact wpow_nonneg hw G
  have main := fun s : Bool => both_retry (P := fun _ => (0 : ℝ)) (fun _ => le_rfl)
    hLS0 hw (dd x) (dd s) wmin K (hv x) (hv s)
    (fun k _ => rfl) hdis (R := R) (Rstep := Rstep) (ERstep := ER) (rhoStep := rhoStep)
    (rho := rhoN (piA x) (piB x) (muA x) (muB x) rhoStep)
    (cJ := junkN (piA x) (piB x) (muA x) (muB x) qm wmin)
    (cD := fun A => dirtN (piA x) (piB x) (muA x) (muB x) qm (qg x) A)
    (cJO := piA s + piB s) (cDO := fun A => dirtON (muA s) (muB s) (qg s) A)
    hacc hERc' hERs' hERw'
    (fun k _ => le_rfl) hrho0 hrho1
    (fun k _ => le_rfl) (junkN_nonneg wmin (hpA x) (hpB x) (hmA x) (hmB x) hqm)
    (fun k _ A0 => le_rfl) (dirtN_nonneg (hpA x) (hpB x) (hmA x) (hmB x) hqm (hqg x))
    (fun k _ => le_rfl) (add_nonneg (hpA s) (hpB s))
    (fun k _ A0 => le_rfl) (dirtON_nonneg (hmA s) (hmB s) (hqg s))
  refine ⟨⟨(main x).1.1, (main x).1.2.1⟩, fun s _ => ⟨(main s).2.1, (main s).2.2⟩⟩

omit [DecidableEq C] [Fintype C] in
lemma momEv_anti {N N' : Finset (Finset S)} {D : C → Finset (Finset S)} {A : Finset C}
    (h : N ⊆ N') : momEv N' D A ⊆ momEv N D A := by
  intro F hF
  obtain ⟨h1, h2⟩ := mem_momEv.mp hF
  exact mem_momEv.mpr ⟨fun h3 => h1 (h h3), h2⟩

omit [DecidableEq C] [Fintype C] in
/-- Adding an event `X` (covered inside `U` with weight `≤ r`) to the junk flag of a contract:
junk weight `π + r`, the dirt moments are unchanged ("not junk" only gets stronger). -/
lemma Contract.add_junk {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {U : Finset S}
    {J X : Finset (Finset S)} {D : C → Finset (Finset S)} {pi r : ℝ} {mu : Finset C → ℝ}
    (hc : Contract w U J D pi mu)
    (hX : ∃ E : Finset (Finset S), Covered X E ∧ (∀ G ∈ E, G ⊆ U) ∧ weight w E ≤ r) :
    Contract w U (J ∪ X) D (pi + r) mu := by
  obtain ⟨E1, c1, s1, w1⟩ := hc.1
  obtain ⟨E2, c2, s2, w2⟩ := hX
  refine ⟨⟨E1 ∪ E2, L2_cover_union c1 c2, fun G hG => ?_,
    (L2_weight_union hw E1 E2).trans (add_le_add w1 w2)⟩, fun A hA => ?_⟩
  · rcases Finset.mem_union.mp hG with h | h
    · exact s1 G h
    · exact s2 G h
  · obtain ⟨E, c, sE, wE⟩ := hc.2 A hA
    exact ⟨E, covered_mono (momEv_anti Finset.subset_union_left) c, sE, wE⟩

/-- `check_contract` with FAILURE COUNTED AS JUNK: if all `K` attempts are rejected, the
(non-)delivered block is declared junk in both sectors. The event "all `K` attempts rejected"
(`prefixEv R K`) is covered inside the attempts' sources with weight `≤ ρ^K`, so both junk
weights get `+ ρ^K`; the dirt moments are those of `check_contract`. -/
theorem check_contract_fail {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (x : Bool) (wmin K : ℕ)
    (SA SB St : ℕ → Finset S) (Src : ℕ → C → Finset S)
    (JA JB : ℕ → Bool → Finset (Finset S)) (DA DB : ℕ → Bool → C → Finset (Finset S))
    (Mc : ℕ → C → Finset (Finset S)) (f : ℕ → Bool → C → Finset (Finset S))
    (R Rstep : ℕ → Finset (Finset S))
    (piA piB : Bool → ℝ) (muA muB : Bool → Finset C → ℝ) (qm : ℝ) (qg : Bool → ℝ)
    (rhoStep : ℝ)
    (hA : ∀ k < K, ∀ s, Contract w (SA k) (JA k s) (DA k s) (piA s) (muA s))
    (hB : ∀ k < K, ∀ s, Contract w (SB k) (JB k s) (DB k s) (piB s) (muB s))
    (hM : ∀ k < K, StepContract w (Src k) (Mc k) qm)
    (hf : ∀ k < K, ∀ s, StepContract w (Src k) (f k s) (qg s))
    (hAB : ∀ k < K, Disjoint (SA k) (SB k)) (hAt : ∀ k < K, Disjoint (SA k) (St k))
    (hBt : ∀ k < K, Disjoint (SB k) (St k))
    (hsrc : ∀ k < K, ∀ c, Src k c ⊆ St k)
    (hsd : ∀ k < K, ∀ c c', c ≠ c' → Disjoint (Src k c) (Src k c'))
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (SA i ∪ SB i ∪ St i) (SA j ∪ SB j ∪ St j))
    (hRs : ∀ k < K, ∃ E : Finset (Finset S), Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St k) ∧
      weight w E ≤ rhoStep)
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ JA k x ∨ F ∈ JB k x ∨ (∃ c, F ∈ DA k x c) ∨
      (∃ c, F ∈ DB k x c) ∨ F ∈ Rstep k)
    (hpA : ∀ s, 0 ≤ piA s) (hpB : ∀ s, 0 ≤ piB s) (hmA : ∀ s A, 0 ≤ muA s A)
    (hmB : ∀ s A, 0 ≤ muB s A) (hqm : 0 ≤ qm) (hqg : ∀ s, 0 ≤ qg s) (hr : 0 ≤ rhoStep)
    (hrho1 : rhoN (piA x) (piB x) (muA x) (muB x) rhoStep < 1) :
    Contract w ((Finset.range K).biUnion fun k => SA k ∪ SB k ∪ St k)
      (deliv R (fun k => (evData (JA k x) (JB k x) (DA k x) (DB k x) (Mc k) (f k x)).Jout wmin) K
        ∪ prefixEv R K)
      (fun c => deliv R (fun k =>
        (evData (JA k x) (JB k x) (DA k x) (DB k x) (Mc k) (f k x)).Dout c) K)
      (junkN (piA x) (piB x) (muA x) (muB x) qm wmin /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep) +
        rhoN (piA x) (piB x) (muA x) (muB x) rhoStep ^ K)
      (fun A => dirtN (piA x) (piB x) (muA x) (muB x) qm (qg x) A /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep)) ∧
    ∀ s, s ≠ x →
    Contract w ((Finset.range K).biUnion fun k => SA k ∪ SB k ∪ St k)
      (deliv R (fun k => JA k s ∪ JB k s) K ∪ prefixEv R K)
      (fun c => deliv R (fun k =>
        (evData (JA k s) (JB k s) (DA k s) (DB k s) (Mc k) (f k s)).DoutO c) K)
      ((piA s + piB s) / (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep) +
        rhoN (piA x) (piB x) (muA x) (muB x) rhoStep ^ K)
      (fun A => dirtON (muA s) (muB s) (qg s) A /
        (1 - rhoN (piA x) (piB x) (muA x) (muB x) rhoStep)) := by
  classical
  have base := check_contract hw x wmin K SA SB St Src JA JB DA DB Mc f R Rstep piA piB muA
    muB qm qg rhoStep hA hB hM hf hAB hAt hBt hsrc hsd hdis hRs hacc hpA hpB hmA hmB hqm hqg
    hr hrho1
  -- the rejection covers of the checked sector, as in `check_contract`
  let dd : ℕ → CheckData S C := fun k =>
    mkData w (SA k) (SB k) (St k) (Src k) (JA k x) (JB k x) (DA k x) (DB k x) (Mc k) (f k x)
      (piA x) (piB x) qm (qg x) (muA x) (muB x)
  have hv : ∀ k < K, (dd k).Valid w := fun k hk =>
    mkData_valid (hAB k hk) (hAt k hk) (hBt k hk) (hsrc k hk) (hsd k hk) (hA k hk x)
      (hB k hk x) (hM k hk) (hf k hk x)
  let ER : ℕ → Finset (Finset S) := fun k =>
    pick fun E => Covered (Rstep k) E ∧ (∀ G ∈ E, G ⊆ St k) ∧ weight w E ≤ rhoStep
  let RR : ℕ → Finset (Finset S) := fun k => (dd k).ERej (ER k)
  have hRc : ∀ k < K, Covered (R k) (RR k) := fun k hk =>
    reject_covered (hv k hk) (hacc k hk) (pick_spec (hRs k hk)).1
  have hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ SA k ∪ SB k ∪ St k := fun k hk =>
    reject_subset (hv k hk) (pick_spec (hRs k hk)).2.1
  have hRw : ∀ k < K, weight w (RR k) ≤ rhoN (piA x) (piB x) (muA x) (muB x) rhoStep :=
    fun k hk => reject_weight hw (hv k hk) (pick_spec (hRs k hk)).2.2
  have fail : ∃ E : Finset (Finset S), Covered (prefixEv R K) E ∧
      (∀ G ∈ E, G ⊆ (Finset.range K).biUnion fun k => SA k ∪ SB k ∪ St k) ∧
      weight w E ≤ rhoN (piA x) (piB x) (muA x) (muB x) rhoStep ^ K := by
    refine ⟨prefixFam RR K, prefix_covered K hRc, prefixFam_subset K hRsub, ?_⟩
    rw [weight_prefixFam K hRsub hdis]
    calc ∏ j ∈ Finset.range K, weight w (RR j)
        ≤ ∏ _j ∈ Finset.range K, rhoN (piA x) (piB x) (muA x) (muB x) rhoStep :=
          Finset.prod_le_prod (fun j _ => weight_nonneg hw _)
            (fun j hj => hRw j (Finset.mem_range.mp hj))
      _ = _ := by simp
  exact ⟨base.1.add_junk hw fail, fun s hs => (base.2 s hs).add_junk hw fail⟩

end CheckContract

end Stage3

#print axioms Stage3.O_retry
#print axioms Stage3.both_retry
#print axioms Stage3.mkData_valid
#print axioms Stage3.check_contract
#print axioms Stage3.check_contract_fail

end FTQC
