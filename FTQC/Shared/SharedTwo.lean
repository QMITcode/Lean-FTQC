/-
Stage 5, T1 (and T2 for the shared tree): the TWO-SECTOR purification tree with SHARED
SOURCES and PER-NODE PARAMETERS.

Every block carries, for each sector `s : Bool`, a junk flag and a joint (old, last) dirt
contract (`Contract2`). Both sectors of a block live on the same old region and the same
latest-step sources. A node `node x np l r` checks sector `x` with its own parameters `np`
(`K`, `w_min`, `q_m`, `q_g s`, `ρ_step`), survivor `l`, partner `r`. In the checked sector the
step dirt `M` of the partner's side may use the latest-step sources of the survivor copy at
the same coordinates (the corrected hypothesis of REPORT4); in the other sector no condition on
coordinates is needed (REPORT4 F12). Rejection is decided by the checked sector, and both
sectors are evaluated at the SAME delivered attempt (the same `deliv (R p) _ K`). Failure of
all attempts is junk in both sectors (`+ ρ^K`).

Built on stages 1-4, all unchanged.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

/-- A two-sector tree of checks with per-node parameters. Leaves carry a joint contract per
sector; `node x np l r` checks sector `x` with parameters `np`. -/
inductive TTree (C : Type*) where
  | leaf (pi : Bool → ℝ) (mu : Bool → Finset C → Finset C → ℝ) : TTree C
  | node (x : Bool) (np : Params) (l r : TTree C) : TTree C

/-- Physical realization, indexed by positions and attempts. -/
structure TPhys (S C : Type*) where
  leafJ : TPos → Bool → Finset (Finset S)
  leafDo : TPos → Bool → C → Finset (Finset S)
  leafDl : TPos → Bool → C → Finset (Finset S)
  leafT : TPos → Finset S
  leafL : TPos → C → Finset S
  St0 : TPos → ℕ → Finset S
  Src : TPos → ℕ → C → Finset S
  /-- partner-side step dirt of the checked sector -/
  M : TPos → ℕ → C → Finset (Finset S)
  /-- fresh dirt, per sector -/
  f : TPos → ℕ → Bool → C → Finset (Finset S)
  R : TPos → ℕ → Finset (Finset S)
  Rstep : TPos → ℕ → Finset (Finset S)

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-! ### A rejection cover for one attempt (checked sector), exported -/

/-- The rejection cover of one attempt of a check with shared sources, inside the attempt's
old region, with weight `≤ ρ_S`. (This is the cover built inside `check_contract2`.) -/
theorem rej_cover2 [Fintype S] [Fintype C] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {TA TB St0 : Finset S} {SL SLB Src : C → Finset S} {JA JB R Rstep : Finset (Finset S)}
    {DAo DAl DBo DBl M f : C → Finset (Finset S)} {piA piB qm qg rhoStep : ℝ}
    {muA muB : Finset C → Finset C → ℝ}
    (hA : Contract2 w TA SL JA DAo DAl piA muA) (hB : Contract2 w TB SLB JB DBo DBl piB muB)
    (hM : ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S), Covered (momEv ∅ M A) E ∧
      (∀ G ∈ E, G ⊆ St0 ∪ A.biUnion SL) ∧ weight w E ≤ qm ^ A.card)
    (hf : StepContract w Src f qg)
    (hRs : ∃ E : Finset (Finset S), Covered Rstep E ∧ (∀ G ∈ E, G ⊆ St0) ∧
      weight w E ≤ rhoStep)
    (hacc : ∀ F ∈ R, F ∈ JA ∨ F ∈ JB ∨ (∃ c, F ∈ DAo c ∪ DAl c) ∨
      (∃ c, F ∈ DBo c ∪ DBl c) ∨ F ∈ Rstep)
    (hs : Surv TA SL) (hd : StepDisj TA SL (TB ∪ univ.biUnion SLB) St0 Src) :
    ∃ RR : Finset (Finset S), Covered R RR ∧
      (∀ G ∈ RR, G ⊆ oldR TA SL (TB ∪ univ.biUnion SLB) St0) ∧
      weight w RR ≤ rhoS piA piB muA muB rhoStep := by
  classical
  have hBw := hB.whole hw
  have hv := mkSh_valid hw hA hBw hM hf hs hd
  obtain ⟨ER, cER, sER, wER⟩ := hRs
  have hEB1 : ∀ c : C, ∃ E : Finset (Finset S),
      Covered (momEv JB (fun c => DBo c ∪ DBl c) {c}) E ∧
      (∀ G ∈ E, G ⊆ TB ∪ univ.biUnion SLB) ∧ weight w E ≤ wholeMu muB {c} :=
    fun c => hBw.2 {c} (Finset.singleton_nonempty c)
  choose EB1 cEB1 sEB1 wEB1 using hEB1
  refine ⟨_, Shared.reject_covered hv hacc cEB1 cER, fun G hG => ?_,
    Shared.reject_weight hw hv wEB1 wER⟩
  exact ((Shared.reject_subset hv sEB1 sER) G hG).trans
    (mkSh_old w TA SL (TB ∪ univ.biUnion SLB) St0 Src JA JB DAo DAl DBo DBl M f piA piB qm qg
      muA muB)

/-! ### Sources and numbers -/

section Defs

variable [Fintype C]

/-- latest-step sources of the block delivered at `p` -/
def lastT (ph : TPhys S C) : TTree C → TPos → C → Finset S
  | .leaf _ _, p => ph.leafL p
  | .node _ np _ _, p => fun c => (Finset.range np.K).biUnion fun k => ph.Src p k c

/-- old region of the block delivered at `p` -/
def oldT (ph : TPhys S C) : TTree C → TPos → Finset S
  | .leaf _ _, p => ph.leafT p
  | .node _ np l r, p => (Finset.range np.K).biUnion fun k =>
      oldR (oldT ph l ((false, k) :: p)) (lastT ph l ((false, k) :: p))
        (oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)))
        (ph.St0 p k)

/-- contract numbers, per sector: junk weight and joint moment -/
abbrev NumT (C : Type*) := (Bool → ℝ) × (Bool → Finset C → Finset C → ℝ)

/-- `ρ` of a node checking sector `x` -/
def rhoT (np : Params) (x : Bool) (a b : NumT C) : ℝ :=
  rhoS (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.rhoStep

/-- other-sector joint moment of one attempt (`other_attempt`) -/
def otherMu (muA muB : Finset C → Finset C → ℝ) (qg : ℝ) (A A' : Finset C) : ℝ :=
  (∑ A2 ∈ A.powerset, wholeMu muA A2 * prime (wholeMu muB) (A \ A2)) * qg ^ A'.card

/-- the one-check formulas, both sectors, per-node parameters -/
noncomputable def nodeNumsT (np : Params) (x : Bool) (a b : NumT C) : NumT C :=
  (fun s => if s = x then
      junkS (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.qm np.wmin / (1 - rhoT np x a b) +
        rhoT np x a b ^ np.K
    else (a.1 s + b.1 s) / (1 - rhoT np x a b) + rhoT np x a b ^ np.K,
   fun s A A' => if s = x then
      jointS (a.1 x) (b.1 x) (a.2 x) (b.2 x) np.qm (np.qg x) A A' / (1 - rhoT np x a b)
    else otherMu (a.2 s) (b.2 s) (np.qg s) A A' / (1 - rhoT np x a b))

noncomputable def numsT : TTree C → NumT C
  | .leaf pi mu => (pi, mu)
  | .node x np l r => nodeNumsT np x (numsT l) (numsT r)

/-- admissibility: leaf numbers and node parameters nonnegative, `ρ < 1` at every node -/
def AdmT : TTree C → Prop
  | .leaf pi mu => (∀ s, 0 ≤ pi s) ∧ ∀ s A A', 0 ≤ mu s A A'
  | .node x np l r => AdmT l ∧ AdmT r ∧ 0 ≤ np.qm ∧ (∀ s, 0 ≤ np.qg s) ∧
      0 ≤ np.rhoStep ∧ rhoT np x (numsT l) (numsT r) < 1

lemma otherMu_nonneg {muA muB : Finset C → Finset C → ℝ} {qg : ℝ} (hA : ∀ A A', 0 ≤ muA A A')
    (hB : ∀ A A', 0 ≤ muB A A') (hg : 0 ≤ qg) (A A' : Finset C) : 0 ≤ otherMu muA muB qg A A' :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (wholeMu_nonneg hA _)
    (prime_nonneg (wholeMu_nonneg hB) _)) (pow_nonneg hg _)

theorem numsT_nonneg :
    ∀ t : TTree C, AdmT t → (∀ s, 0 ≤ (numsT t).1 s) ∧ ∀ s A A', 0 ≤ (numsT t).2 s A A' := by
  intro t
  induction t with
  | leaf pi mu => intro h; exact h
  | node x np l r ihl ihr =>
    rintro ⟨hl, hr, hqm, hqg, hrs, hrho⟩
    obtain ⟨pl, ml⟩ := ihl hl
    obtain ⟨pr, mr⟩ := ihr hr
    have hpos : 0 ≤ 1 - rhoT np x (numsT l) (numsT r) := by linarith
    have h0 : 0 ≤ rhoT np x (numsT l) (numsT r) := rhoS_nonneg (pl x) (pr x) (ml x) (mr x) hrs
    refine ⟨fun s => ?_, fun s A A' => ?_⟩
    · simp only [numsT, nodeNumsT]
      split_ifs
      · exact add_nonneg (div_nonneg (junkS_nonneg _ (pl x) (pr x) (ml x) (mr x) hqm) hpos)
          (pow_nonneg h0 _)
      · exact add_nonneg (div_nonneg (add_nonneg (pl s) (pr s)) hpos) (pow_nonneg h0 _)
    · simp only [numsT, nodeNumsT]
      split_ifs
      · exact div_nonneg (jointS_nonneg (pl x) (pr x) (ml x) (mr x) hqm (hqg x) A A') hpos
      · exact div_nonneg (otherMu_nonneg (ml s) (mr s) (hqg s) A A') hpos

/-- The disjointness structure (as `DisjS` of stage 4, with per-node `K`). -/
def DisjT (ph : TPhys S C) : TTree C → TPos → Prop
  | .leaf _ _, p => Surv (ph.leafT p) (ph.leafL p)
  | .node _ np l r, p =>
      (∀ k < np.K, DisjT ph l ((false, k) :: p) ∧ DisjT ph r ((true, k) :: p) ∧
        StepDisj (oldT ph l ((false, k) :: p)) (lastT ph l ((false, k) :: p))
          (oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)))
          (ph.St0 p k) (ph.Src p k)) ∧
      ∀ i j, i < j → j < np.K →
        Disjoint (attR (oldT ph l ((false, i) :: p)) (lastT ph l ((false, i) :: p))
            (oldT ph r ((true, i) :: p) ∪ univ.biUnion (lastT ph r ((true, i) :: p)))
            (ph.St0 p i) (ph.Src p i))
          (attR (oldT ph l ((false, j) :: p)) (lastT ph l ((false, j) :: p))
            (oldT ph r ((true, j) :: p) ∪ univ.biUnion (lastT ph r ((true, j) :: p)))
            (ph.St0 p j) (ph.Src p j))

theorem surv_of_disjT [Fintype S] (ph : TPhys S C) :
    ∀ (t : TTree C) (p : TPos), DisjT ph t p → Surv (oldT ph t p) (lastT ph t p) := by
  intro t
  induction t with
  | leaf pi mu => intro p h; exact h
  | node x np l r _ _ =>
    intro p h
    exact out_surv (fun k hk => (h.1 k hk).2.2) h.2

end Defs

/-! ### Events and hypotheses -/

section Events

variable [Fintype S] [Fintype C]

/-- (junk flag, old dirt, last dirt) per sector -/
abbrev Blk2 (S C : Type*) :=
  (Bool → Finset (Finset S)) × (Bool → C → Finset (Finset S)) × (Bool → C → Finset (Finset S))

/-- stage-2 event data of attempt `k` at `p`, checked sector `x`, `D = old ∪ last` -/
def evKT (ph : TPhys S C) (p : TPos) (k : ℕ) (x : Bool) (a b : Blk2 S C) : CheckData S C :=
  evData (a.1 x) (b.1 x) (fun c => a.2.1 x c ∪ a.2.2 x c) (fun c => b.2.1 x c ∪ b.2.2 x c)
    (ph.M p k) (ph.f p k x)

/-- The delivered block of a node checking `x`. Checked sector: junk = delivered `J'` or all
attempts rejected, old = delivered inherited dirt, last = delivered fresh dirt. Other sector:
junk = delivered `J_A ∪ J_B` or all rejected, old = delivered `D_A ∪ D_B`, last = delivered
fresh dirt. -/
def nodeEvT (ph : TPhys S C) (np : Params) (x : Bool) (p : TPos) (a b : ℕ → Blk2 S C) :
    Blk2 S C :=
  (fun s => deliv (ph.R p) (fun k => if s = x then (evKT ph p k x (a k) (b k)).Jout np.wmin
      else (a k).1 s ∪ (b k).1 s) np.K ∪ prefixEv (ph.R p) np.K,
   fun s c => deliv (ph.R p) (fun k => if s = x then (evKT ph p k x (a k) (b k)).inhD c
      else ((a k).2.1 s c ∪ (a k).2.2 s c) ∪ ((b k).2.1 s c ∪ (b k).2.2 s c)) np.K,
   fun s c => deliv (ph.R p) (fun k => ph.f p k s c) np.K)

def blkT (ph : TPhys S C) : TTree C → TPos → Blk2 S C
  | .leaf _ _, p => (ph.leafJ p, ph.leafDo p, ph.leafDl p)
  | .node x np l r, p => nodeEvT ph np x p (fun k => blkT ph l ((false, k) :: p))
      (fun k => blkT ph r ((true, k) :: p))

/-- Hypotheses at every instance: leaf joint contracts (both sectors); the checked-sector
step dirt `M` covered inside `St0 ∪ ⋃_{c∈A}` (survivor copy's latest-step sources at `c`);
fresh dirt of every sector covered inside `⋃_{c∈A} Src c`; rejecting step events inside
`St0`; the acceptance rule in the checked sector. -/
def GoodT (ph : TPhys S C) (w : S → ℝ) : TTree C → TPos → Prop
  | .leaf pi mu, p => ∀ s, Contract2 w (ph.leafT p) (ph.leafL p) (ph.leafJ p s)
      (ph.leafDo p s) (ph.leafDl p s) (pi s) (mu s)
  | .node x np l r, p => ∀ k < np.K,
      GoodT ph w l ((false, k) :: p) ∧ GoodT ph w r ((true, k) :: p) ∧
      (∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
        Covered (momEv ∅ (ph.M p k) A) E ∧
        (∀ G ∈ E, G ⊆ ph.St0 p k ∪ A.biUnion (lastT ph l ((false, k) :: p))) ∧
        weight w E ≤ np.qm ^ A.card) ∧
      (∀ s, StepContract w (ph.Src p k) (ph.f p k s) (np.qg s)) ∧
      (∃ E : Finset (Finset S), Covered (ph.Rstep p k) E ∧ (∀ G ∈ E, G ⊆ ph.St0 p k) ∧
        weight w E ≤ np.rhoStep) ∧
      (∀ F ∈ ph.R p k, F ∈ (blkT ph l ((false, k) :: p)).1 x ∨
        F ∈ (blkT ph r ((true, k) :: p)).1 x ∨
        (∃ c, F ∈ (blkT ph l ((false, k) :: p)).2.1 x c ∪ (blkT ph l ((false, k) :: p)).2.2 x c) ∨
        (∃ c, F ∈ (blkT ph r ((true, k) :: p)).2.1 x c ∪ (blkT ph r ((true, k) :: p)).2.2 x c) ∨
        F ∈ ph.Rstep p k)

end Events

/-! ### The two-sector tree theorem -/

section Main

variable [Fintype S] [Fintype C]

theorem tree_contract_two {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C) :
    ∀ (t : TTree C) (p : TPos), AdmT t → GoodT ph w t p → DisjT ph t p →
      ∀ s, Contract2 w (oldT ph t p) (lastT ph t p) ((blkT ph t p).1 s)
        ((blkT ph t p).2.1 s) ((blkT ph t p).2.2 s) ((numsT t).1 s) ((numsT t).2 s) := by
  classical
  intro t
  induction t with
  | leaf pi mu => intro p _ hg _ s; exact hg s
  | node x np l r ihl ihr =>
    intro p hadm hg hd s
    obtain ⟨hal, har, hqm, hqg, hrs, hrho⟩ := hadm
    obtain ⟨pl, ml⟩ := numsT_nonneg l hal
    obtain ⟨pr, mr⟩ := numsT_nonneg r har
    have hA2 : ∀ s', ∀ k < np.K, Contract2 w (oldT ph l ((false, k) :: p))
        (lastT ph l ((false, k) :: p)) ((blkT ph l ((false, k) :: p)).1 s')
        ((blkT ph l ((false, k) :: p)).2.1 s') ((blkT ph l ((false, k) :: p)).2.2 s')
        ((numsT l).1 s') ((numsT l).2 s') :=
      fun s' k hk => ihl _ hal (hg k hk).1 (hd.1 k hk).1 s'
    have hB2 : ∀ s', ∀ k < np.K, Contract2 w (oldT ph r ((true, k) :: p))
        (lastT ph r ((true, k) :: p)) ((blkT ph r ((true, k) :: p)).1 s')
        ((blkT ph r ((true, k) :: p)).2.1 s') ((blkT ph r ((true, k) :: p)).2.2 s')
        ((numsT r).1 s') ((numsT r).2 s') :=
      fun s' k hk => ihr _ har (hg k hk).2.1 (hd.1 k hk).2.1 s'
    by_cases hs : s = x
    · subst hs
      have key := check_contract2 hw np.wmin np.K
        (fun k => oldT ph l ((false, k) :: p)) (fun k => oldT ph r ((true, k) :: p))
        (ph.St0 p)
        (fun k => lastT ph l ((false, k) :: p)) (fun k => lastT ph r ((true, k) :: p))
        (ph.Src p)
        (fun k => (blkT ph l ((false, k) :: p)).1 s) (fun k => (blkT ph r ((true, k) :: p)).1 s)
        (fun k => (blkT ph l ((false, k) :: p)).2.1 s)
        (fun k => (blkT ph l ((false, k) :: p)).2.2 s)
        (fun k => (blkT ph r ((true, k) :: p)).2.1 s)
        (fun k => (blkT ph r ((true, k) :: p)).2.2 s)
        (ph.M p) (fun k => ph.f p k s) (ph.R p) (ph.Rstep p)
        ((numsT l).1 s) ((numsT r).1 s) np.qm (np.qg s) np.rhoStep ((numsT l).2 s)
        ((numsT r).2 s)
        (hA2 s) (hB2 s)
        (fun k hk => (hg k hk).2.2.1) (fun k hk => (hg k hk).2.2.2.1 s)
        (fun k hk => (hg k hk).2.2.2.2.1) (fun k hk => (hg k hk).2.2.2.2.2)
        (fun k hk => surv_of_disjT ph l _ (hd.1 k hk).1) (fun k hk => (hd.1 k hk).2.2) hd.2
        (pl s) (pr s) (ml s) (mr s) hqm (hqg s) hrs hrho
      have e1 : (blkT ph (.node s np l r) p).1 s = deliv (ph.R p) (fun k =>
          (evKT ph p k s (blkT ph l ((false, k) :: p)) (blkT ph r ((true, k) :: p))).Jout
            np.wmin) np.K ∪ prefixEv (ph.R p) np.K := by
        simp only [blkT, nodeEvT, if_true]
      have e2 : (blkT ph (.node s np l r) p).2.1 s = fun c => deliv (ph.R p) (fun k =>
          (evKT ph p k s (blkT ph l ((false, k) :: p)) (blkT ph r ((true, k) :: p))).inhD c)
            np.K := by
        simp only [blkT, nodeEvT, if_true]
      have e3 : (numsT (.node s np l r)).1 s =
          junkS ((numsT l).1 s) ((numsT r).1 s) ((numsT l).2 s) ((numsT r).2 s) np.qm np.wmin /
            (1 - rhoS ((numsT l).1 s) ((numsT r).1 s) ((numsT l).2 s) ((numsT r).2 s)
              np.rhoStep) +
          rhoS ((numsT l).1 s) ((numsT r).1 s) ((numsT l).2 s) ((numsT r).2 s) np.rhoStep ^
            np.K := by
        simp only [numsT, nodeNumsT, rhoT, if_true]
      have e4 : (numsT (.node s np l r)).2 s = fun A A' =>
          jointS ((numsT l).1 s) ((numsT r).1 s) ((numsT l).2 s) ((numsT r).2 s) np.qm
            (np.qg s) A A' /
            (1 - rhoS ((numsT l).1 s) ((numsT r).1 s) ((numsT l).2 s) ((numsT r).2 s)
              np.rhoStep) := by
        simp only [numsT, nodeNumsT, rhoT, if_true]
      rw [e1, e2, e3, e4]
      exact key
    · -- the other sector, through `other_retry`, with the checked sector's rejection covers
      have hrej : ∀ k < np.K, ∃ RR : Finset (Finset S), Covered (ph.R p k) RR ∧
          (∀ G ∈ RR, G ⊆ oldR (oldT ph l ((false, k) :: p)) (lastT ph l ((false, k) :: p))
            (oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)))
            (ph.St0 p k)) ∧
          weight w RR ≤ rhoT np x (numsT l) (numsT r) := fun k hk =>
        rej_cover2 hw (hA2 x k hk) (hB2 x k hk) (hg k hk).2.2.1 ((hg k hk).2.2.2.1 x)
          (hg k hk).2.2.2.2.1 (hg k hk).2.2.2.2.2 (surv_of_disjT ph l _ (hd.1 k hk).1)
          (hd.1 k hk).2.2
      choose! RR hRc hRs hRw using hrej
      have hEJA : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph l ((false, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph l ((false, k) :: p)) ∧ weight w E ≤ (numsT l).1 s :=
        fun k hk => (hA2 s k hk).1
      choose! EJA hJA sJA wJA using hEJA
      have hEAL : ∀ k < np.K, ∀ A A' : Finset C, Disjoint A A' → (A ∪ A').Nonempty →
          ∃ E : Finset (Finset S), Covered (jointEv ((blkT ph l ((false, k) :: p)).1 s)
            ((blkT ph l ((false, k) :: p)).2.1 s) ((blkT ph l ((false, k) :: p)).2.2 s) A A') E ∧
          (∀ G ∈ E, G ⊆ oldT ph l ((false, k) :: p) ∪ A'.biUnion (lastT ph l ((false, k) :: p))) ∧
          weight w E ≤ (numsT l).2 s A A' :=
        fun k hk A A' h1 h2 => (hA2 s k hk).2 A A' h1 h2
      choose! EAL hAL sAL wAL using hEAL
      have hBw : ∀ k < np.K, Contract w (oldT ph r ((true, k) :: p) ∪
          univ.biUnion (lastT ph r ((true, k) :: p))) ((blkT ph r ((true, k) :: p)).1 s)
          (fun c => (blkT ph r ((true, k) :: p)).2.1 s c ∪ (blkT ph r ((true, k) :: p)).2.2 s c)
          ((numsT r).1 s) (wholeMu ((numsT r).2 s)) := fun k hk => (hB2 s k hk).whole hw
      have hEJB : ∀ k < np.K, ∃ E : Finset (Finset S),
          Covered ((blkT ph r ((true, k) :: p)).1 s) E ∧
          (∀ G ∈ E, G ⊆ oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p))) ∧
          weight w E ≤ (numsT r).1 s := fun k hk => (hBw k hk).1
      choose! EJB hJB sJB wJB using hEJB
      have hEB : ∀ k < np.K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
          Covered (momEv ((blkT ph r ((true, k) :: p)).1 s) (fun c =>
            (blkT ph r ((true, k) :: p)).2.1 s c ∪ (blkT ph r ((true, k) :: p)).2.2 s c) A) E ∧
          (∀ G ∈ E, G ⊆ oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p))) ∧
          weight w E ≤ wholeMu ((numsT r).2 s) A := fun k hk A hA => (hBw k hk).2 A hA
      choose! EB hB sB wB using hEB
      have hEf : ∀ k < np.K, ∀ A : Finset C, A.Nonempty → ∃ E : Finset (Finset S),
          Covered (momEv ∅ (ph.f p k s) A) E ∧ (∀ G ∈ E, G ⊆ A.biUnion (ph.Src p k)) ∧
          weight w E ≤ np.qg s ^ A.card := fun k hk A hA => (hg k hk).2.2.2.1 s A hA
      choose! Ef hf sf wf using hEf
      have hrho0 : 0 ≤ rhoT np x (numsT l) (numsT r) :=
        rhoS_nonneg (pl x) (pr x) (ml x) (mr x) hrs
      have o := other_retry hw np.K
        (TA := fun k => oldT ph l ((false, k) :: p))
        (SB := fun k => oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)))
        (St0 := ph.St0 p) (SL := fun k => lastT ph l ((false, k) :: p)) (Src := ph.Src p)
        (JA := fun k => (blkT ph l ((false, k) :: p)).1 s)
        (JB := fun k => (blkT ph r ((true, k) :: p)).1 s) (R := ph.R p) (RR := RR)
        (DAo := fun k => (blkT ph l ((false, k) :: p)).2.1 s)
        (DAl := fun k => (blkT ph l ((false, k) :: p)).2.2 s)
        (DB := fun k c => (blkT ph r ((true, k) :: p)).2.1 s c ∪
          (blkT ph r ((true, k) :: p)).2.2 s c)
        (f := fun k => ph.f p k s)
        (piA := (numsT l).1 s) (piB := (numsT r).1 s) (qg := np.qg s)
        (rho := rhoT np x (numsT l) (numsT r))
        (muAL := (numsT l).2 s) (muB := wholeMu ((numsT r).2 s))
        hJA sJA wJA hJB sJB wJB hAL sAL wAL hB sB wB hf sf wf
        (fun k hk => (hd.1 k hk).2.2) hRc hRs hRw hd.2 (pl s) (pr s) (ml s)
        (fun A => wholeMu_nonneg (mr s) A) (hqg s) hrho0 hrho
      have e1 : (blkT ph (.node x np l r) p).1 s = deliv (ph.R p) (fun k =>
          (blkT ph l ((false, k) :: p)).1 s ∪ (blkT ph r ((true, k) :: p)).1 s) np.K ∪
            prefixEv (ph.R p) np.K := by
        simp only [blkT, nodeEvT, hs, if_false]
      have e2 : (blkT ph (.node x np l r) p).2.1 s = fun c => deliv (ph.R p) (fun k =>
          ((blkT ph l ((false, k) :: p)).2.1 s c ∪ (blkT ph l ((false, k) :: p)).2.2 s c) ∪
          ((blkT ph r ((true, k) :: p)).2.1 s c ∪ (blkT ph r ((true, k) :: p)).2.2 s c)) np.K := by
        simp only [blkT, nodeEvT, hs, if_false]
      have e3 : (numsT (.node x np l r)).1 s =
          ((numsT l).1 s + (numsT r).1 s) / (1 - rhoT np x (numsT l) (numsT r)) +
            rhoT np x (numsT l) (numsT r) ^ np.K := by
        simp only [numsT, nodeNumsT, hs, if_false]
      have e4 : (numsT (.node x np l r)).2 s = fun A A' =>
          otherMu ((numsT l).2 s) ((numsT r).2 s) (np.qg s) A A' /
            (1 - rhoT np x (numsT l) (numsT r)) := by
        simp only [numsT, nodeNumsT, hs, if_false]
      rw [e1, e2, e3, e4]
      exact o

/-- Probability form at the root, both sectors: junk, and the moments of the whole delivered
dirt `old ∪ last`. -/
theorem tree_two_pr {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C) (t : TTree C) (p : TPos) (hadm : AdmT t)
    (hg : GoodT ph w t p) (hd : DisjT ph t p) (s : Bool) :
    Pr P ((blkT ph t p).1 s) ≤ (numsT t).1 s ∧
    (∀ A : Finset C, A.Nonempty →
      Pr P (momEv ((blkT ph t p).1 s) (fun c => (blkT ph t p).2.1 s c ∪ (blkT ph t p).2.2 s c) A)
        ≤ wholeMu ((numsT t).2 s) A) := by
  have h := tree_contract_two hw ph t p hadm hg hd s
  refine ⟨(h.pr hP hLS).1, fun A hA => ?_⟩
  obtain ⟨E, h1, -, h3⟩ := (h.whole hw).2 A hA
  exact (L1_cover_bound hP hLS h1).trans h3

end Main

end Shared

#print axioms Shared.rej_cover2
#print axioms Shared.numsT_nonneg
#print axioms Shared.surv_of_disjT
#print axioms Shared.tree_contract_two
#print axioms Shared.tree_two_pr

end FTQC
