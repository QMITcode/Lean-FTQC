/-
Stage 10A: a non-vacuity instance of the RELAXED two-level closure theorem
(`TwoLevelC.closure_treesR`, hypotheses `TreeHypR`) in which all three new kinds of sharing
occur, none of which stage 7's `TreeHypG` allows.

Physical sources `Fin 7`, every weight `p = 1/100`:
  0  the survivor leaf's first-round source (in its old region `leafT`);
  1  the survivor leaf's second-round source (its latest-step set `leafL · 0`);
  2  the partner leaf's second-round source (its `leafL · 0`);
  3  the step's transversal CX at column 0 (in `St0 [] 0` and column-local: `St0c [] 0 0`);
  4  the step's measurement location (in `St0 [] 0`);
  5  the survivor's correction (in `Src [] 0 0`);
  6  the program's inner event.
Inner events `Fin 6` (no inner ancillas, `t1 = 0`, one inner coordinate):
  e0 = {0}           survivor leaf junk event (first EC round);
  e1 = {0, 1}        survivor leaf LAST event: shares 0 with the junk event (R5);
  e2 = {2}           partner leaf last event;
  e3 = {1, 2, 3, 4}  partner measurement = rejecting event: shares 1 with the survivor's latest
                     step (R1), 2 with the PARTNER's latest step (R3), 3 with the correction;
  e4 = {1, 3, 5}     survivor correction (both sectors): shares 1 with the survivor's latest
                     step and 3 (column-local CX) with the measurement (R4);
  e5 = {6}           the program's inner event.
Outer tree: one check node (sector `false`, `K = 1`, `w_min = 1`, `gm = (4p)^|A|`,
`gf = (3p)^|A|`, `ρ_step = 4p`), survivor and partner raw preparations, one column. Program:
one outer event, `t2 = 0`, consuming the delivered outer ancilla, inner event e5.

`U = 7p/(1-8p) + 8p + p + (5p + 5p^2)/(1-8p) = 2033/9200` at `p = 1/100` (`U_evalR`). The exact
probability of the final event for independent faults is `1 - (1-p)^6 = 0.0585...`
(`nvR.py`, brute force over the `2^7` patterns, exact rationals).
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
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Check.NonVacuity6
import FTQC.Check.NonVacuity7
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace NVR

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns

noncomputable def pp : ℝ := 1 / 100
lemma pp_nonneg : 0 ≤ pp := by norm_num [pp]

noncomputable def wR : Fin 7 → ℝ := fun _ => pp

/-- locations of the inner events (one inner coordinate) -/
def LocE : Fin 6 → Finset (Fin 7) := ![{0}, {0, 1}, {2}, {1, 2, 3, 4}, {1, 3, 5}, {6}]

def J1E : Empty → Finset (Finset (Fin 7)) := fun q => q.elim
def D1E : Empty → Fin 1 → Finset (Finset (Fin 7)) := fun q => q.elim
def R1E : Empty → Finset (Fin 7) := fun q => q.elim
def pi1E : Empty → ℝ := fun q => q.elim
def mu1E : Empty → Finset (Fin 1) → ℝ := fun q => q.elim

/-- bad events and weights of the inner events -/
def evR (e : Fin 6) : Finset (Finset (Fin 7)) :=
  coneBad J1E D1E (fun _ => LocE e) ([] : List Empty) 0
noncomputable def vR (e : Fin 6) : ℝ := coneW wR (fun _ => LocE e) ([] : List Empty) pi1E mu1E 0

/-- the outer purification tree: one check at `[]`, one attempt; survivor at `[(false, 0)]`,
partner at `[(true, 0)]` -/
def ocR0 : OCone (Fin 7) (Fin 6) (Fin 1) where
  leafT p := if p = [(false, 0)] then {0} else ∅
  leafL p _ := if p = [(false, 0)] then {1} else if p = [(true, 0)] then {2} else ∅
  St0 p k := if p = [] ∧ k = 0 then {3, 4} else ∅
  Src p k _ := if p = [] ∧ k = 0 then {5} else ∅
  leafJE p _ := if p = [(false, 0)] then {0} else ∅
  leafDoE _ _ _ := ∅
  leafDlE p _ _ := if p = [(false, 0)] then {1} else if p = [(true, 0)] then {2} else ∅
  measE _ _ _ := {3}
  freshE _ _ _ _ := {4}
  rejE _ _ := {3}
  R _ _ := anyEv evR {3}

def ocR : OConeR (Fin 7) (Fin 6) (Fin 1) :=
  ⟨ocR0, fun p k _ => if p = [] ∧ k = 0 then {3} else ∅⟩

/-- leaf numbers: survivor (no old dirt, last rate `2p`, junk `p`), partner (last rate `p`) -/
noncomputable def muS : Bool → Finset (Fin 1) → Finset (Fin 1) → ℝ :=
  fun _ A A' => 0 ^ A.card * (2 * pp) ^ A'.card
noncomputable def muP : Bool → Finset (Fin 1) → Finset (Fin 1) → ℝ :=
  fun _ A A' => 0 ^ A.card * pp ^ A'.card

noncomputable def npR : ParamsG (Fin 1) :=
  ⟨1, 1, powRate (4 * pp), fun _ => powRate (3 * pp), 4 * pp⟩

noncomputable def lS : TTreeG (Fin 1) := .leaf (fun _ => pp) muS
noncomputable def lP : TTreeG (Fin 1) := .leaf (fun _ => 0) muP
noncomputable def tBR : TTreeG (Fin 1) := .node false npR lS lP

/-- the program's outer event: column 0 is dirty (`t2 = 0`) -/
noncomputable def D2E (c : Fin 1) : Finset (Finset (Fin 7)) :=
  (blkT (ocR.toOCone.ph evR) tBR.forget []).2.1 false c ∪
    (blkT (ocR.toOCone.ph evR) tBR.forget []).2.2 false c

noncomputable def XR : TwoLevelC (Fin 7) (Fin 1) (Fin 1) (Fin 6) Empty Unit Unit where
  R1 := R1E
  J1 := J1E
  D1 := D1E
  pi1 := pi1E
  mu1 := mu1E
  Loc1 := fun e _ => LocE e
  anc1 := fun _ => []
  Fail := evR
  t1 := 0
  T2 := fun _ => oldT (ocR.toOCone.ph evR) tBR.forget []
  L2 := fun _ => lastT (ocR.toOCone.ph evR) tBR.forget []
  J2 := fun _ => (blkT (ocR.toOCone.ph evR) tBR.forget []).1 false
  D2 := fun _ => D2E
  pi2 := fun _ => (numsTG tBR).1 false
  mu2 := fun _ => wholeMu ((numsTG tBR).2 false)
  inner2 := fun _ _ => {5}
  Col := fun _ _ => {6}
  anc2 := fun _ => [()]
  Exc := fun _ => univ.filter (fun F => F ∈ evR 5 ∨ F ∈ D2E 0)
  t2 := 0
  del2 := univ

lemma Xev : XR.ev1 = evR := rfl
lemma Xv : XR.v wR = vR := rfl

lemma RegER (e : Fin 6) : XR.RegE e = LocE e := by
  ext x
  simp [TwoLevelC.RegE, XR]

/-! ### Weights of the inner events -/

lemma vR_eq (e : Fin 6) : vR e = ((LocE e).card : ℝ) * pp := by
  unfold vR
  rw [NV6.coneW_nil, NV7.pc1, Finset.sum_singleton]
  simp [locMu, wR, Finset.sum_const]

lemma valsR : vR 0 = pp ∧ vR 1 = 2 * pp ∧ vR 2 = pp ∧ vR 3 = 4 * pp ∧ vR 4 = 3 * pp ∧
    vR 5 = pp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [vR_eq] <;>
    simp only [show (LocE 0).card = 1 from rfl, show (LocE 1).card = 2 from rfl,
      show (LocE 2).card = 1 from rfl, show (LocE 3).card = 4 from rfl,
      show (LocE 4).card = 3 from rfl, show (LocE 5).card = 1 from rfl] <;> push_cast <;> ring

/-! ### The numbers of the outer tree -/

lemma wS (s : Bool) : wholeMu (muS s) {0} = 2 * pp := by
  rw [NV7.wholeMu_single]; simp [muS]
lemma wP (s : Bool) : wholeMu (muP s) {0} = pp := by
  rw [NV7.wholeMu_single]; simp [muP]

lemma rhoR : rhoTG npR false (numsTG lS) (numsTG lP) = 8 * pp := by
  simp only [rhoTG, rhoS, numsTG, lS, lP, npR, Fin.sum_univ_one, wS, wP]
  ring

lemma muYR : muYsG (muP false) (powRate (4 * pp)) {0} = 5 * pp := by
  unfold muYsG muYG
  rw [NV7.sum_ps1]
  simp [prime, wP, powRate]
  ring

lemma junkR : junkG pp 0 (muS false) (muP false) (powRate (4 * pp)) 1 = 7 * pp := by
  unfold junkG
  rw [NV7.pc1, Finset.sum_singleton, NV7.sum_ps1]
  simp only [Finset.sdiff_empty, Finset.sdiff_self, NV7.wholeMu_empty, wS]
  simp [prime, muYR]
  ring

lemma inhR : inhG pp 0 (muS false) (muP false) (powRate (4 * pp)) {0} = 2 * pp + 5 * pp ^ 2 := by
  unfold inhG
  rw [NV7.sum_ps1]
  simp [zbG, muS, muYR]
  ring

lemma numsR : (numsTG tBR).1 false = 7 * pp / (1 - 8 * pp) + 8 * pp ∧
    wholeMu ((numsTG tBR).2 false) {0} = (5 * pp + 5 * pp ^ 2) / (1 - 8 * pp) := by
  have e1 : (numsTG tBR).1 false = junkG pp 0 (muS false) (muP false) (powRate (4 * pp)) 1 /
      (1 - rhoTG npR false (numsTG lS) (numsTG lP)) +
      rhoTG npR false (numsTG lS) (numsTG lP) ^ 1 := by
    simp only [tBR, numsTG, nodeNumsTG, if_true]
    rfl
  have e2 : (numsTG tBR).2 false = fun A A' =>
      jointG pp 0 (muS false) (muP false) (powRate (4 * pp)) (powRate (3 * pp)) A A' /
        (1 - rhoTG npR false (numsTG lS) (numsTG lP)) := by
    simp only [tBR, numsTG, nodeNumsTG, if_true]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e1, rhoR, junkR, pow_one]
  · rw [e2, NV7.wholeMu_single]
    simp only [jointG, inhR, prime, powRate, rhoR]
    simp
    ring

/-! ### Hypotheses -/

lemma hbaseR : ∀ a b : SAddr (Fin 1), a ≠ b →
    Disjoint ((ocR.toOCone.ph XR.ev1).base a) ((ocR.toOCone.ph XR.ev1).base b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x ha hb
  cases a <;> cases b <;> simp only [TPhys.base, OCone.ph, ocR, ocR0] at ha hb <;>
    (try split_ifs at ha hb) <;> simp_all <;> exact hab (Subsingleton.elim _ _)

/-- the old region of the delivered outer ancilla -/
lemma oldRR : oldT (ocR.toOCone.ph evR) tBR.forget [] = {0, 1, 2, 3, 4} := by
  simp only [tBR, npR, lS, lP, TTreeG.forget, ParamsG.toP, oldT, lastT, OCone.ph, ocR, ocR0,
    oldR]
  decide

lemma colMu_sing (e : Fin 6) (A : Finset (Fin 1)) :
    colMu vR (fun _ => ({e} : Finset (Fin 6))) A = vR e ^ A.card := by
  simp [colMu]

lemma colMu_emp (A : Finset (Fin 1)) :
    colMu vR (fun _ => (∅ : Finset (Fin 6))) A = 0 ^ A.card := by
  simp [colMu]

lemma goodS : GoodCR ocR XR.ev1 XR.RegE (XR.v wR) lS [(false, 0)] := by
  rw [Xv]
  obtain ⟨h0, h1, -, -, -, -⟩ := valsR
  refine ⟨fun s => ?_, fun s A A' _ _ => ?_, fun s e he => ?_, fun s c e he => ?_,
    fun s c e he => ?_, fun s c c' h => absurd (Subsingleton.elim c c') h⟩
  · show ∑ e ∈ (if ([(false, 0)] : TPos) = [(false, 0)] then {0} else ∅ : Finset (Fin 6)),
      vR e ≤ pp
    simp only [if_true, Finset.sum_singleton, h0]; rfl
  · show colMu vR (fun _ => ∅) A * colMu vR (fun _ => if ([(false, 0)] : TPos) = [(false, 0)]
      then {1} else if ([(false, 0)] : TPos) = [(true, 0)] then {2} else ∅) A' ≤ muS s A A'
    simp only [if_true]; rw [colMu_emp, colMu_sing, h1]; rfl
  · simp only [ocR, ocR0, if_true, Finset.mem_singleton] at he
    rw [he, RegER]; simp [ocR, ocR0, LocE]
  · simp [ocR, ocR0] at he
  · simp only [ocR, ocR0, if_true, Finset.mem_singleton] at he
    rw [he, RegER]; simp [ocR, ocR0, LocE]

lemma goodP : GoodCR ocR XR.ev1 XR.RegE (XR.v wR) lP [(true, 0)] := by
  rw [Xv]
  obtain ⟨-, -, h2, -, -, -⟩ := valsR
  refine ⟨fun s => ?_, fun s A A' _ _ => ?_, fun s e he => ?_, fun s c e he => ?_,
    fun s c e he => ?_, fun s c c' h => absurd (Subsingleton.elim c c') h⟩
  · simp [ocR, ocR0]
  · show colMu vR (fun _ => ∅) A * colMu vR (fun _ => if ([(true, 0)] : TPos) = [(false, 0)]
      then {1} else if ([(true, 0)] : TPos) = [(true, 0)] then {2} else ∅) A' ≤ muP s A A'
    simp only [if_true, show ([(true, 0)] : TPos) ≠ [(false, 0)] by decide, if_false]
    rw [colMu_emp, colMu_sing, h2]; rfl
  · simp [ocR, ocR0] at he
  · simp [ocR, ocR0] at he
  · simp only [ocR, ocR0, show ([(true, 0)] : TPos) ≠ [(false, 0)] by decide, if_true, if_false,
      Finset.mem_singleton] at he
    rw [he, RegER]; simp [ocR, ocR0, LocE]

lemma lastS (c : Fin 1) :
    lastT (ocR.toOCone.ph XR.ev1) lS.forget [(false, 0)] c = {1} := rfl
lemma lastP (c : Fin 1) :
    lastT (ocR.toOCone.ph XR.ev1) lP.forget [(true, 0)] c = {2} := rfl

lemma goodR : GoodCR ocR XR.ev1 XR.RegE (XR.v wR) tBR [] := by
  intro k hk
  have hk0 : k = 0 := by
    have : k < 1 := hk
    omega
  subst hk0
  obtain ⟨-, -, -, h3, h4, -⟩ := valsR
  have hp := pp_nonneg
  refine ⟨goodS, goodP, fun c => ?_, fun c e he => ?_,
    fun c c' h => absurd (Subsingleton.elim c c') h,
    fun c c' h => absurd (Subsingleton.elim c c') h, fun A _ => ?_, fun s c e he => ?_,
    fun s c c' h => absurd (Subsingleton.elim c c') h, fun s A _ => ?_, fun e he => ?_, ?_,
    fun F hF => Or.inr (Or.inr (Or.inr (Or.inr hF)))⟩
  · -- the column-local CX lies in the step region
    show (if ([] : TPos) = [] ∧ (0 : ℕ) = 0 then ({3} : Finset (Fin 7)) else ∅) ⊆
      (if ([] : TPos) = [] ∧ (0 : ℕ) = 0 then ({3, 4} : Finset (Fin 7)) else ∅)
    simp only [and_self, if_true]; decide
  · -- R3: measurement cone in `St0 ∪` survivor's AND partner's latest step
    simp only [ocR, ocR0, Finset.mem_singleton] at he
    rw [he, RegER, lastS, lastP]
    simp only [ocR, ocR0, and_self, if_true]
    decide
  · -- measurement column moment ≤ gm
    rw [Xv]
    show colMu vR (fun _ => {3}) A ≤ powRate (4 * pp) A
    rw [colMu_sing, h3]; rfl
  · -- R4: correction cone in `Src ∪` latest steps `∪` column-local step sources
    simp only [ocR, ocR0, Finset.mem_singleton] at he
    rw [he, RegER]
    simp only [freshR]
    rw [lastS, lastP]
    simp only [ocR, ocR0, and_self, if_true]
    decide
  · -- correction column moment ≤ gf
    rw [Xv]
    show colMu vR (fun _ => {4}) A ≤ powRate (3 * pp) A
    rw [colMu_sing, h4]; rfl
  · -- rejecting cone in the attempt's old region
    simp only [ocR, ocR0, Finset.mem_singleton] at he
    rw [he, RegER]
    simp only [attOld, oldR, lS, lP, TTreeG.forget, oldT, lastT, OCone.ph, ocR, ocR0]
    decide
  · -- rejection weight
    rw [Xv]
    show ∑ e ∈ ({3} : Finset (Fin 6)), vR e ≤ 4 * pp
    rw [Finset.sum_singleton, h3]

lemma admR : AdmTG tBR := by
  have hp := pp_nonneg
  refine ⟨⟨fun _ => hp, fun s A A' => ?_⟩, ⟨fun _ => le_rfl, fun s A A' => ?_⟩,
    fun A => powRate_nonneg (by linarith) A, fun s A => powRate_nonneg (by linarith) A, by
      show (0 : ℝ) ≤ 4 * pp; linarith, ?_⟩
  · exact mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg (by linarith) _)
  · exact mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg hp _)
  · show rhoTG npR false (numsTG lS) (numsTG lP) < 1
    rw [rhoR]; norm_num [pp]

theorem treeHypR : XR.TreeHypR wR (fun q => q.elim) (fun q => q.elim) (fun q => q.elim)
    (fun _ => tBR) (fun _ => ocR) (fun _ => false) where
  w_nonneg := fun _ => pp_nonneg
  A_base := fun q => q.elim
  A_adm := fun q => q.elim
  A_good := fun q => q.elim
  eR1 := fun q => q.elim
  eJ1 := fun q => q.elim
  eD1 := fun q => q.elim
  epi1 := fun q => q.elim
  emu1 := fun q => q.elim
  E_nodup := fun _ => List.nodup_nil
  E_loc := fun _ i i' h => absurd (Subsingleton.elim i i') h
  E_locanc := fun _ a ha => by simp [XR] at ha
  E_ancdisj := fun _ a ha => by simp [XR] at ha
  E_D1 := fun e F hF => mem_coneBad.mp hF
  B_base := fun _ => hbaseR
  B_adm := fun _ => admR
  B_good := fun _ => goodR
  eT2 := fun _ => rfl
  eL2 := fun _ => rfl
  eJ2 := fun _ => rfl
  eD2 := fun _ => rfl
  epi2 := fun _ => rfl
  emu2 := fun _ => rfl
  O_nodup := fun _ => List.nodup_singleton ()
  O_ancdisj := fun _ a _ b _ h => absurd (Subsingleton.elim a b) h
  O_cone := fun o c e he => by
    have he' : e = 5 := Finset.mem_singleton.mp he
    rw [he', RegER]
    exact Finset.Subset.refl _
  O_coldisj := fun o c c' h => absurd (Subsingleton.elim c c') h
  O_oldcol := fun o b _ c => by
    show Disjoint ({6} : Finset (Fin 7)) (oldT (ocR.toOCone.ph evR) tBR.forget [])
    rw [oldRR]; decide
  O_lastcol := fun o b _ c c' h => absurd (Subsingleton.elim c c') h
  O_del := fun _ _ _ => Finset.mem_univ _
  O_D1 := fun o F hF => by
    refine Or.inr (NV7.pos_filter (a := (0 : Fin 1)) ?_)
    rcases (Finset.mem_filter.mp hF).2 with h | h
    · exact Or.inl ⟨5, Finset.mem_singleton_self _, Or.inl h⟩
    · exact Or.inr ⟨(), List.mem_singleton_self _, h⟩

/-! ### Exact evaluation of the bound -/

/-- The final bound of the instance:
`U = 7p/(1-8p) + 8p + p + (5p + 5p^2)/(1-8p) = 2033/9200`. -/
theorem U_evalR : XR.U wR = 2033 / 9200 := by
  obtain ⟨n1, n2⟩ := numsR
  show (∑ b ∈ (univ : Finset Unit), (numsTG tBR).1 false) +
    ∑ o : Unit, progW vR (fun _ => {5}) [()] (fun _ => wholeMu ((numsTG tBR).2 false)) 0 =
      2033 / 9200
  rw [NV6.progW_single, NV7.pc1, Finset.sum_singleton, NV7.sum_ps1]
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_self]
  simp [prime, n1, n2, colMu, valsR.2.2.2.2.2]
  norm_num [pp]

/-- The relaxed closure theorem applies to the instance. -/
theorem instanceR {P : Finset (Fin 7) → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P wR) :
    Pr P XR.Final ≤ 2033 / 9200 :=
  ((TwoLevelC.closure_treesR treeHypR).2 hP hLS).trans U_evalR.le

/-- The three kinds of sharing of the instance, and why stage 7's hypotheses fail.
(R5) the survivor leaf's last event e1 and its junk event e0 have cones sharing source 0, and
the last cone is not inside the leaf's latest-step set (stage 7 asked for it).
(R3) the measurement event e3 and the partner's last event e2 share source 2, which is the
partner's latest-step set; the measurement cone is not inside `St0 ∪` (survivor's latest
step) (stage 7's condition); a fault on source 2 dirties the partner's latest step and makes the
attempt rejected.
(R4) the survivor's correction e4 shares source 1 with the survivor's last event e1 and the
column-local CX source 3 with the measurement e3; the correction cone is not inside
`Src [] 0 0` (stage 7's condition). -/
theorem featuresR :
    (∃ x np l r, tBR = .node x np l r ∧ np.K = 1) ∧
    -- R5
    (0 : Fin 6) ∈ ocR.leafJE [(false, 0)] false ∧ (1 : Fin 6) ∈ ocR.leafDlE [(false, 0)] false 0 ∧
    ¬ Disjoint (XR.RegE 1) (XR.RegE 0) ∧ ¬ (XR.RegE 1 ⊆ ocR.leafL [(false, 0)] 0) ∧
    -- R3
    (3 : Fin 6) ∈ ocR.measE [] 0 0 ∧ (2 : Fin 6) ∈ ocR.leafDlE [(true, 0)] false 0 ∧
    ¬ Disjoint (XR.RegE 3) (XR.RegE 2) ∧ ¬ Disjoint (XR.RegE 3) (ocR.leafL [(true, 0)] 0) ∧
    ¬ (XR.RegE 3 ⊆ ocR.St0 [] 0 ∪ ocR.leafL [(false, 0)] 0) ∧
    (3 : Fin 6) ∈ ocR.rejE [] 0 ∧ ({2} : Finset (Fin 7)) ∈ ocR.R [] 0 ∧
    ({2} : Finset (Fin 7)) ∈ (ocR.toOCone.ph evR).leafDl [(true, 0)] false 0 ∧
    -- R4
    (4 : Fin 6) ∈ ocR.freshE [] 0 false 0 ∧ ¬ Disjoint (XR.RegE 4) (XR.RegE 1) ∧
    ¬ Disjoint (XR.RegE 4) (ocR.leafL [(false, 0)] 0) ∧
    ¬ Disjoint (XR.RegE 4) (XR.RegE 3) ∧ ¬ (XR.RegE 4 ⊆ ocR.Src [] 0 0) ∧
    XR.RegE 4 ∩ XR.RegE 3 ⊆ ocR.St0c [] 0 0 ∪ ocR.leafL [(false, 0)] 0 := by
  refine ⟨⟨false, npR, lS, lP, rfl, rfl⟩, by decide, by decide, ?_, ?_, by decide, by decide,
    ?_, ?_, ?_, by decide, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [RegER]) <;> (try decide)

/-- Nonemptiness: the final event contains the single fault on the partner's latest-step
source 2 (rejection, counted as junk) and the single fault on the correction source 5. -/
theorem nonemptyR : ({2} : Finset (Fin 7)) ∈ XR.Final ∧ ({6} : Finset (Fin 7)) ∈ XR.Final := by
  have hrej : ({2} : Finset (Fin 7)) ∈ ocR.R [] 0 :=
    mem_anyEv.mpr ⟨3, by decide, mem_coneBad.mpr (Or.inr
      (NV6.dirt_pos (c := 0) ⟨2, by decide, by decide⟩))⟩
  have h6 : ({6} : Finset (Fin 7)) ∈ evR 5 :=
    mem_coneBad.mpr (Or.inr (NV6.dirt_pos (c := 0) ⟨6, by decide, by decide⟩))
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(), Finset.mem_univ _, ?_⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨(), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl h6⟩⟩⟩⟩
  show ({2} : Finset (Fin 7)) ∈ deliv (ocR.R []) _ 1 ∪ prefixEv (ocR.R []) 1
  refine Finset.mem_union_right _ ((mem_prefixEv 1).mpr fun j hj => ?_)
  have : j = 0 := by omega
  subst this
  exact hrej

end NVR

#print axioms NVR.treeHypR
#print axioms NVR.U_evalR
#print axioms NVR.instanceR
#print axioms NVR.featuresR
#print axioms NVR.nonemptyR

end FTQC
