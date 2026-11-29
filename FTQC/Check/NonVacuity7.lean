/-
Stage 7, R3: a non-vacuity instance of the R1+R2 two-level closure theorem (tree form
`closure_treesCG`) whose outer ancilla comes from a tree with a CHECK NODE, in which the
partner's measurement event shares a physical source with the survivor's latest-step event
at the same column, that measurement event is also the rejecting event, and the program
consumes an inner ancilla. The bound is evaluated exactly (`U_eval7`).

Physical sources `Fin 10`, every weight `p = 1/100`. Attempt `k ∈ {0, 1}` of the check:
  4k+0  survivor copy's latest-step location (its last-dirt event `e = 4k`), SHARED with the
        partner's measurement event `e = 4k+1`;
  4k+1  the measurement's own location (in `St0 [] k`);
  4k+2  the survivor's fresh correction (event `4k+2`, in `Src [] k 0`);
  4k+3  the partner copy's old dirt (event `4k+3`, in its old region).
  8     the program's inner event `8`, which also consumes the inner ancilla;
  9     the inner ancilla (a raw preparation, i.e. a leaf of a disjoint-source tree).
Inner events `Fin 9`, one inner coordinate, `t1 = 0`. Outer: one column, `t2 = 0`, one outer
event consuming the outer ancilla. Outer tree: one check node (sector `false` checked,
`K = 2`, `w_min = 1`, rates `gm A = (2p)^|A|`, `gf A = p^|A|`, `ρ_step = 2p`) with a
raw-preparation survivor and a raw-preparation partner. The measurement event of attempt `k`
is the rejecting event of attempt `k` (`R [] k` = "measurement event bad"); its cone
`{4k, 4k+1}` is NOT inside `St0 [] k = {4k+1}` (so stage 6's G2.5 fails) but inside
`St0 ∪` (survivor's latest step), as R1 allows.

`U = 6p/(1-4p) + (4p)^2 + 2p = 841/10000` (`U_eval7`); the exact probability for independent
faults is computed by `nv7.py`.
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
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace NV7

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns

/-! ### Generic evaluation lemmas for one column / one coordinate -/

lemma sum_ps1 (f : Finset (Fin 1) → ℝ) :
    ∑ A ∈ ({0} : Finset (Fin 1)).powerset, f A = f ∅ + f {0} := by
  have h : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [h, Finset.sum_pair (Finset.singleton_ne_empty 0).symm]

lemma pos_filter {α : Type*} [Fintype α] {p : α → Prop} {inst : DecidablePred p} {a : α}
    (ha : p a) : 0 < (@Finset.filter α p inst univ).card :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

lemma pc1 : powersetCard 1 (univ : Finset (Fin 1)) = {{0}} := by decide

lemma wholeMu_single {C : Type*} [DecidableEq C] (mu : Finset C → Finset C → ℝ) (c : C) :
    wholeMu mu {c} = mu ∅ {c} + mu {c} ∅ := by
  unfold wholeMu prime2
  have hp : ({c} : Finset C).powerset = {∅, {c}} := by
    ext s
    simp [Finset.subset_singleton_iff]
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty c).symm]
  simp

lemma wholeMu_empty {C : Type*} [DecidableEq C] (mu : Finset C → Finset C → ℝ) :
    wholeMu mu ∅ = 1 := by
  simp [wholeMu, prime2]

/-! ### The instance -/

noncomputable def pp : ℝ := 1 / 100
lemma pp_nonneg : 0 ≤ pp := by norm_num [pp]

noncomputable def w7 : Fin 10 → ℝ := fun _ => pp

/-- locations of the inner events (one inner coordinate) -/
def LocE : Fin 9 → Finset (Fin 10) := ![{0}, {0, 1}, {2}, {3}, {4}, {4, 5}, {6}, {7}, {8}]

/-- the program's inner event `8` consumes the inner ancilla -/
def ancE (e : Fin 9) : List Unit := if e = 8 then [()] else []

/-- the inner ancilla: a raw preparation (leaf of a disjoint-source tree) on source 9, never
junk, dirty iff source 9 is faulty -/
def phA7 : Phys (Fin 10) (Fin 1) where
  leafJ _ _ := ∅
  leafD _ _ _ := univ.filter (fun F => (9 : Fin 10) ∈ F)
  leafSrc p := if p = [] then {9} else ∅
  St _ _ := ∅
  Src _ _ _ := ∅
  Mc _ _ _ := ∅
  f _ _ _ _ := ∅
  R _ _ := ∅
  Rstep _ _ := ∅

noncomputable def tA7 : NTree (Fin 1) := .leaf (fun _ => 0) (fun _ _ => pp)

def J1E : Unit → Finset (Finset (Fin 10)) := fun _ => ∅
def D1E : Unit → Fin 1 → Finset (Finset (Fin 10)) :=
  fun _ _ => univ.filter (fun F => (9 : Fin 10) ∈ F)
def R1E : Unit → Finset (Fin 10) := fun _ => {9}
noncomputable def pi1E : Unit → ℝ := fun _ => 0
noncomputable def mu1E : Unit → Finset (Fin 1) → ℝ := fun _ _ => pp

/-- bad events and weights of the inner events -/
def ev7 (e : Fin 9) : Finset (Finset (Fin 10)) := coneBad J1E D1E (fun _ => LocE e) (ancE e) 0
noncomputable def v7 (e : Fin 9) : ℝ := coneW w7 (fun _ => LocE e) (ancE e) pi1E mu1E 0

/-- the outer purification tree: one check at `[]`, attempts `k = 0, 1`; survivor copies at
`[(false, k)]`, partner copies at `[(true, k)]` -/
def oc7 : OCone (Fin 10) (Fin 9) (Fin 1) where
  leafT p := if p = [(true, 0)] then {3} else if p = [(true, 1)] then {7} else ∅
  leafL p _ := if p = [(false, 0)] then {0} else if p = [(false, 1)] then {4} else ∅
  St0 p k := if p = [] ∧ k = 0 then {1} else if p = [] ∧ k = 1 then {5} else ∅
  Src p k _ := if p = [] ∧ k = 0 then {2} else if p = [] ∧ k = 1 then {6} else ∅
  leafJE _ _ := ∅
  leafDoE p _ _ := if p = [(true, 0)] then {3} else if p = [(true, 1)] then {7} else ∅
  leafDlE p _ _ := if p = [(false, 0)] then {0} else if p = [(false, 1)] then {4} else ∅
  measE _ k _ := if k = 0 then {1} else {5}
  freshE _ k _ _ := if k = 0 then {2} else {6}
  rejE _ k := if k = 0 then {1} else {5}
  R _ k := anyEv ev7 (if k = 0 then {1} else {5})

/-- leaf numbers: survivor (no old dirt, last dirt rate `p`), partner (old dirt rate `p`) -/
noncomputable def muS : Bool → Finset (Fin 1) → Finset (Fin 1) → ℝ :=
  fun _ A A' => 0 ^ A.card * pp ^ A'.card
noncomputable def muP : Bool → Finset (Fin 1) → Finset (Fin 1) → ℝ :=
  fun _ A A' => pp ^ A.card * 0 ^ A'.card

noncomputable def np7 : ParamsG (Fin 1) := ⟨2, 1, powRate (2 * pp), fun _ => powRate pp, 2 * pp⟩

noncomputable def lS : TTreeG (Fin 1) := .leaf (fun _ => 0) muS
noncomputable def lP : TTreeG (Fin 1) := .leaf (fun _ => 0) muP
noncomputable def tB7 : TTreeG (Fin 1) := .node false np7 lS lP

/-- the program's outer event: column 0 is dirty (`t2 = 0`) -/
noncomputable def D2E (c : Fin 1) : Finset (Finset (Fin 10)) :=
  (blkT (oc7.ph ev7) tB7.forget []).2.1 false c ∪ (blkT (oc7.ph ev7) tB7.forget []).2.2 false c

noncomputable def X7 : TwoLevelC (Fin 10) (Fin 1) (Fin 1) (Fin 9) Unit Unit Unit where
  R1 := R1E
  J1 := J1E
  D1 := D1E
  pi1 := pi1E
  mu1 := mu1E
  Loc1 := fun e _ => LocE e
  anc1 := ancE
  Fail := ev7
  t1 := 0
  T2 := fun _ => oldT (oc7.ph ev7) tB7.forget []
  L2 := fun _ => lastT (oc7.ph ev7) tB7.forget []
  J2 := fun _ => (blkT (oc7.ph ev7) tB7.forget []).1 false
  D2 := fun _ => D2E
  pi2 := fun _ => (numsTG tB7).1 false
  mu2 := fun _ => wholeMu ((numsTG tB7).2 false)
  inner2 := fun _ _ => {8}
  Col := fun _ _ => {8, 9}
  anc2 := fun _ => [()]
  Exc := fun _ => univ.filter (fun F => F ∈ ev7 8 ∨ F ∈ D2E 0)
  t2 := 0
  del2 := univ

lemma Xev : X7.ev1 = ev7 := rfl
lemma Xv : X7.v w7 = v7 := rfl

lemma LocE0 : LocE 0 = {0} := rfl
lemma LocE1 : LocE 1 = {0, 1} := rfl
lemma LocE2 : LocE 2 = {2} := rfl
lemma LocE3 : LocE 3 = {3} := rfl
lemma LocE4 : LocE 4 = {4} := rfl
lemma LocE5 : LocE 5 = {4, 5} := rfl
lemma LocE6 : LocE 6 = {6} := rfl
lemma LocE7 : LocE 7 = {7} := rfl
lemma LocE8 : LocE 8 = {8} := rfl

lemma RegE7 {e : Fin 9} (h : e ≠ 8) : X7.RegE e = LocE e := by
  ext x
  simp [TwoLevelC.RegE, X7, ancE, h]

lemma RegE7_8 : X7.RegE 8 = {8, 9} := by
  ext x
  simp [TwoLevelC.RegE, X7, ancE, R1E, LocE8]

/-! ### Weights of the inner events -/

lemma v7_nil {e : Fin 9} (h : e ≠ 8) : v7 e = ∑ x ∈ LocE e, w7 x := by
  have ha : ancE e = [] := by simp [ancE, h]
  unfold v7
  rw [ha, NV6.coneW_nil, pc1, Finset.sum_singleton]
  simp [locMu]

lemma v7_8 : v7 8 = 2 * pp := by
  unfold v7 coneW coneTail
  have ha : ancE 8 = [()] := by simp [ancE]
  rw [ha, pc1, Finset.sum_singleton]
  show (∑ a ∈ [()].toFinset, pi1E a) +
    multiMu (oMu w7 (fun _ => LocE 8) mu1E) [none, some ()] {0} = 2 * pp
  rw [NV6.multiMu_pair, sum_ps1]
  simp [pi1E, mu1E, oMu, locMu, prime, LocE8, w7]
  ring

lemma vals7 : v7 0 = pp ∧ v7 1 = 2 * pp ∧ v7 2 = pp ∧ v7 3 = pp ∧ v7 4 = pp ∧
    v7 5 = 2 * pp ∧ v7 6 = pp ∧ v7 7 = pp ∧ v7 8 = 2 * pp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v7_8⟩
  · rw [v7_nil (by decide), LocE0, Finset.sum_singleton]; rfl
  · rw [v7_nil (by decide), LocE1, Finset.sum_pair (by decide)]; simp only [w7]; ring
  · rw [v7_nil (by decide), LocE2, Finset.sum_singleton]; rfl
  · rw [v7_nil (by decide), LocE3, Finset.sum_singleton]; rfl
  · rw [v7_nil (by decide), LocE4, Finset.sum_singleton]; rfl
  · rw [v7_nil (by decide), LocE5, Finset.sum_pair (by decide)]; simp only [w7]; ring
  · rw [v7_nil (by decide), LocE6, Finset.sum_singleton]; rfl
  · rw [v7_nil (by decide), LocE7, Finset.sum_singleton]; rfl

lemma v7_nonneg (e : Fin 9) : 0 ≤ v7 e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := vals7
  have hp := pp_nonneg
  fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | (rw [h0]; linarith) | (rw [h1]; linarith) | (rw [h2]; linarith) | (rw [h3]; linarith)
    | (rw [h4]; linarith) | (rw [h5]; linarith) | (rw [h6]; linarith) | (rw [h7]; linarith)
    | (rw [h8]; linarith)

/-! ### The numbers of the outer tree -/

lemma muS0 (s : Bool) : muS s ∅ {0} = pp ∧ muS s {0} ∅ = 0 := by
  simp [muS]
lemma muP0 (s : Bool) : muP s ∅ {0} = 0 ∧ muP s {0} ∅ = pp := by
  simp [muP]

lemma wS (s : Bool) : wholeMu (muS s) {0} = pp := by
  rw [wholeMu_single]; obtain ⟨a, b⟩ := muS0 s; rw [a, b]; ring
lemma wP (s : Bool) : wholeMu (muP s) {0} = pp := by
  rw [wholeMu_single]; obtain ⟨a, b⟩ := muP0 s; rw [a, b]; ring

lemma rho7 : rhoTG np7 false (numsTG lS) (numsTG lP) = 4 * pp := by
  simp only [rhoTG, rhoS, numsTG, lS, lP, np7, Fin.sum_univ_one, wS, wP]
  ring

lemma muY7 : muYsG (muP false) (powRate (2 * pp)) {0} = 3 * pp := by
  unfold muYsG muYG
  rw [sum_ps1]
  simp [prime, wP, powRate]
  ring

lemma junk7 : junkG 0 0 (muS false) (muP false) (powRate (2 * pp)) 1 = 4 * pp := by
  unfold junkG
  rw [pc1, Finset.sum_singleton, sum_ps1]
  simp only [Finset.sdiff_empty, Finset.sdiff_self, wholeMu_empty, wS]
  simp [prime, muY7]
  ring

lemma inh7 : inhG 0 0 (muS false) (muP false) (powRate (2 * pp)) {0} = pp := by
  unfold inhG
  rw [sum_ps1]
  simp [zbG, muS]

lemma nums7 : (numsTG tB7).1 false = 4 * pp / (1 - 4 * pp) + (4 * pp) ^ 2 ∧
    wholeMu ((numsTG tB7).2 false) {0} = 2 * pp / (1 - 4 * pp) := by
  have e1 : (numsTG tB7).1 false = junkG 0 0 (muS false) (muP false) (powRate (2 * pp)) 1 /
      (1 - rhoTG np7 false (numsTG lS) (numsTG lP)) +
      rhoTG np7 false (numsTG lS) (numsTG lP) ^ 2 := by
    simp only [tB7, numsTG, nodeNumsTG, if_true]
    rfl
  have e2 : (numsTG tB7).2 false = fun A A' =>
      jointG 0 0 (muS false) (muP false) (powRate (2 * pp)) (powRate pp) A A' /
        (1 - rhoTG np7 false (numsTG lS) (numsTG lP)) := by
    simp only [tB7, numsTG, nodeNumsTG, if_true]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e1, rho7, junk7]
  · rw [e2, wholeMu_single]
    simp only [jointG, inh7, prime, powRate, rho7]
    simp
    ring

/-! ### Hypotheses -/

lemma hbaseA : ∀ a b : Addr, a ≠ b → Disjoint (phA7.base a) (phA7.base b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x ha hb
  cases a <;> cases b <;> simp only [Phys.base, phA7] at ha hb <;>
    (try split_ifs at ha hb) <;> simp_all

lemma goodA : GoodN phA7 w7 tA7 [] := by
  intro s
  refine ⟨⟨∅, fun F hF => by simp [phA7] at hF, fun G hG => by simp at hG, by simp [weight]⟩,
    fun A hA => ⟨{{9}}, fun F hF => ?_, fun G hG => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hA
    have h := (mem_momEv.mp hF).2 c hc
    simp only [phA7, Finset.mem_filter] at h
    exact ⟨{9}, Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr h.2⟩
  · rw [Finset.mem_singleton.mp hG]; simp [phA7]
  · simp [weight, wpow, w7]

lemma hbase7 : ∀ a b : SAddr (Fin 1), a ≠ b →
    Disjoint ((oc7.ph X7.ev1).base a) ((oc7.ph X7.ev1).base b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x ha hb
  cases a <;> cases b <;> simp only [TPhys.base, OCone.ph, oc7] at ha hb <;>
    (try split_ifs at ha hb) <;> simp_all <;> exact hab (Subsingleton.elim _ _)

/-- the old region of the delivered outer ancilla -/
lemma old7 : oldT (oc7.ph ev7) tB7.forget [] = {0, 1, 3, 4, 5, 7} := by
  simp only [tB7, np7, lS, lP, TTreeG.forget, ParamsG.toP, oldT, lastT, OCone.ph, oc7, oldR]
  decide

lemma colMu_sing (e : Fin 9) (A : Finset (Fin 1)) :
    colMu v7 (fun _ => ({e} : Finset (Fin 9))) A = v7 e ^ A.card := by
  simp [colMu]

lemma colMu_emp (A : Finset (Fin 1)) :
    colMu v7 (fun _ => (∅ : Finset (Fin 9))) A = 0 ^ A.card := by
  simp [colMu]

lemma goodS (k : ℕ) (hk : k = 0 ∨ k = 1) :
    GoodCG oc7 X7.ev1 X7.RegE (X7.v w7) lS [(false, k)] := by
  rw [Xv]
  obtain ⟨h0, -, -, -, h4, -, -, -, -⟩ := vals7
  have hDo : ∀ s, oc7.leafDoE [(false, k)] s = fun _ => ∅ := by
    intro s; funext c; rcases hk with rfl | rfl <;> simp [oc7]
  have hDl : ∀ s, oc7.leafDlE [(false, k)] s =
      fun _ => (if k = 0 then {0} else {4} : Finset (Fin 9)) := by
    intro s; funext c; rcases hk with rfl | rfl <;> simp [oc7]
  refine ⟨fun s => by simp [oc7], fun s A A' _ _ => ?_, fun s e he => by simp [oc7] at he,
    fun s c e he => by rw [hDo] at he; simp at he,
    fun s c c' h => absurd (Subsingleton.elim c c') h, fun s c e he => ?_⟩
  · rw [hDo, hDl, colMu_emp]
    rcases hk with rfl | rfl
    · simp only [if_true]; rw [colMu_sing, h0]; rfl
    · simp only [show (1 : ℕ) ≠ 0 by decide, if_false]; rw [colMu_sing, h4]; rfl
  · rw [hDl] at he
    rcases hk with rfl | rfl
    · simp only [if_true, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE0]; simp [oc7]
    · simp only [show (1 : ℕ) ≠ 0 by decide, if_false, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE4]; simp [oc7]

lemma goodP (k : ℕ) (hk : k = 0 ∨ k = 1) :
    GoodCG oc7 X7.ev1 X7.RegE (X7.v w7) lP [(true, k)] := by
  rw [Xv]
  obtain ⟨-, -, -, h3, -, -, -, h7, -⟩ := vals7
  have hDo : ∀ s, oc7.leafDoE [(true, k)] s =
      fun _ => (if k = 0 then {3} else {7} : Finset (Fin 9)) := by
    intro s; funext c; rcases hk with rfl | rfl <;> simp [oc7]
  have hDl : ∀ s, oc7.leafDlE [(true, k)] s = fun _ => ∅ := by
    intro s; funext c; rcases hk with rfl | rfl <;> simp [oc7]
  refine ⟨fun s => by simp [oc7], fun s A A' _ _ => ?_, fun s e he => by simp [oc7] at he,
    fun s c e he => ?_, fun s c c' h => absurd (Subsingleton.elim c c') h,
    fun s c e he => by rw [hDl] at he; simp at he⟩
  · rw [hDo, hDl, colMu_emp]
    rcases hk with rfl | rfl
    · simp only [if_true]; rw [colMu_sing, h3]; rfl
    · simp only [show (1 : ℕ) ≠ 0 by decide, if_false]; rw [colMu_sing, h7]; rfl
  · rw [hDo] at he
    rcases hk with rfl | rfl
    · simp only [if_true, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE3]; simp [oc7]
    · simp only [show (1 : ℕ) ≠ 0 by decide, if_false, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE7]; simp [oc7]

lemma lastS7 (k : ℕ) (c : Fin 1) :
    lastT (oc7.ph X7.ev1) lS.forget [(false, k)] c = oc7.leafL [(false, k)] c := rfl

lemma good7 : GoodCG oc7 X7.ev1 X7.RegE (X7.v w7) tB7 [] := by
  intro k hk
  have hk2 : k = 0 ∨ k = 1 := by
    have : k < 2 := hk
    omega
  obtain ⟨-, h1, h2, -, -, h5, h6, -, -⟩ := vals7
  have hp := pp_nonneg
  refine ⟨goodS k hk2, goodP k hk2, fun c e he => ?_,
    fun c c' h => absurd (Subsingleton.elim c c') h, fun A _ => ?_, fun s c e he => ?_,
    fun s A _ => ?_, fun e he => ?_, ?_,
    fun F hF => Or.inr (Or.inr (Or.inr (Or.inr hF)))⟩
  · -- measurement cones in St0 ∪ (survivor's latest step at the same column)
    rw [lastS7]
    rcases hk2 with rfl | rfl
    · simp only [oc7, if_true, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE1]; simp [oc7]; decide
    · simp only [oc7, show (1 : ℕ) ≠ 0 by decide, if_false, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE5]; simp [oc7]; decide
  · -- measurement column moment ≤ gm
    rw [Xv]
    rcases hk2 with rfl | rfl
    · show colMu v7 (fun _ => if (0 : ℕ) = 0 then {1} else {5}) A ≤ powRate (2 * pp) A
      simp only [if_true]; rw [colMu_sing, h1]; rfl
    · show colMu v7 (fun _ => if (1 : ℕ) = 0 then {1} else {5}) A ≤ powRate (2 * pp) A
      simp only [show (1 : ℕ) ≠ 0 by decide, if_false]; rw [colMu_sing, h5]; rfl
  · -- correction cones in Src
    rcases hk2 with rfl | rfl
    · simp only [oc7, if_true, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE2]; simp [oc7]
    · simp only [oc7, show (1 : ℕ) ≠ 0 by decide, if_false, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE6]; simp [oc7]
  · -- correction column moment ≤ gf
    rw [Xv]
    rcases hk2 with rfl | rfl
    · show colMu v7 (fun _ => if (0 : ℕ) = 0 then {2} else {6}) A ≤ powRate pp A
      simp only [if_true]; rw [colMu_sing, h2]; rfl
    · show colMu v7 (fun _ => if (1 : ℕ) = 0 then {2} else {6}) A ≤ powRate pp A
      simp only [show (1 : ℕ) ≠ 0 by decide, if_false]; rw [colMu_sing, h6]; rfl
  · -- R1: rejecting cones in St0 ∪ (survivor's latest step)
    rcases hk2 with rfl | rfl
    · simp only [oc7, if_true, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE1]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, lastS7]
      simp [oc7] at hx ⊢
      omega
    · simp only [oc7, show (1 : ℕ) ≠ 0 by decide, if_false, Finset.mem_singleton] at he
      rw [he, RegE7 (by decide), LocE5]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, lastS7]
      simp [oc7] at hx ⊢
      omega
  · -- rejection weight
    rw [Xv]
    rcases hk2 with rfl | rfl
    · show ∑ e ∈ (if (0 : ℕ) = 0 then {1} else {5} : Finset (Fin 9)), v7 e ≤ 2 * pp
      simp only [if_true, Finset.sum_singleton, h1]; rfl
    · show ∑ e ∈ (if (1 : ℕ) = 0 then {1} else {5} : Finset (Fin 9)), v7 e ≤ 2 * pp
      simp only [show (1 : ℕ) ≠ 0 by decide, if_false, Finset.sum_singleton, h5]; rfl

lemma adm7 : AdmTG tB7 := by
  have hp := pp_nonneg
  refine ⟨⟨fun _ => le_rfl, fun s A A' => ?_⟩, ⟨fun _ => le_rfl, fun s A A' => ?_⟩,
    fun A => powRate_nonneg (by linarith) A, fun s A => powRate_nonneg hp A, by
      show (0 : ℝ) ≤ 2 * pp; linarith, ?_⟩
  · exact mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg hp _)
  · exact mul_nonneg (pow_nonneg hp _) (pow_nonneg le_rfl _)
  · show rhoTG np7 false (numsTG lS) (numsTG lP) < 1
    rw [rho7]; norm_num [pp]

theorem treeHyp7 : X7.TreeHypG w7 (fun _ => tA7) (fun _ => phA7) (fun _ => false)
    (fun _ => tB7) (fun _ => oc7) (fun _ => false) where
  w_nonneg := fun _ => pp_nonneg
  A_base := fun _ => hbaseA
  A_adm := fun _ => ⟨fun _ => le_rfl, fun _ _ => pp_nonneg⟩
  A_good := fun _ => goodA
  eR1 := fun _ => by simp [X7, R1E, srcN, tA7, phA7]
  eJ1 := fun _ => rfl
  eD1 := fun _ => rfl
  epi1 := fun _ => rfl
  emu1 := fun _ => rfl
  E_nodup := fun e => by
    show (ancE e).Nodup
    unfold ancE; split_ifs <;> simp
  E_loc := fun _ i i' h => absurd (Subsingleton.elim i i') h
  E_locanc := fun e a ha i => by
    have he : e = 8 := by
      by_contra h
      simp [X7, ancE, h] at ha
    subst he
    show Disjoint (LocE 8) (R1E a)
    rw [LocE8]; simp [R1E]
  E_ancdisj := fun _ a _ b _ h => absurd (Subsingleton.elim a b) h
  E_D1 := fun e F hF => mem_coneBad.mp hF
  B_base := fun _ => hbase7
  B_adm := fun _ => adm7
  B_good := fun _ => good7
  eT2 := fun _ => rfl
  eL2 := fun _ => rfl
  eJ2 := fun _ => rfl
  eD2 := fun _ => rfl
  epi2 := fun _ => rfl
  emu2 := fun _ => rfl
  O_nodup := fun _ => List.nodup_singleton ()
  O_ancdisj := fun _ a _ b _ h => absurd (Subsingleton.elim a b) h
  O_cone := fun o c e he => by
    have he' : e = 8 := Finset.mem_singleton.mp he
    rw [he', RegE7_8]
    exact Finset.Subset.refl _
  O_coldisj := fun o c c' h => absurd (Subsingleton.elim c c') h
  O_oldcol := fun o b _ c => by
    show Disjoint ({8, 9} : Finset (Fin 10)) (oldT (oc7.ph ev7) tB7.forget [])
    rw [old7]; decide
  O_lastcol := fun o b _ c c' h => absurd (Subsingleton.elim c c') h
  O_del := fun _ _ _ => Finset.mem_univ _
  O_D1 := fun o F hF => by
    refine Or.inr (pos_filter (a := (0 : Fin 1)) ?_)
    rcases (Finset.mem_filter.mp hF).2 with h | h
    · exact Or.inl ⟨8, Finset.mem_singleton_self _, Or.inl h⟩
    · exact Or.inr ⟨(), List.mem_singleton_self _, h⟩

/-! ### Exact evaluation of the bound -/

/-- The final bound of the instance: `U = 6p/(1-4p) + (4p)^2 + 2p = 841/10000`. -/
theorem U_eval7 : X7.U w7 = 841 / 10000 := by
  obtain ⟨n1, n2⟩ := nums7
  show (∑ b ∈ (univ : Finset Unit), (numsTG tB7).1 false) +
    ∑ o : Unit, progW v7 (fun _ => {8}) [()] (fun _ => wholeMu ((numsTG tB7).2 false)) 0 =
      841 / 10000
  rw [NV6.progW_single, pc1, Finset.sum_singleton, sum_ps1]
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_self]
  simp [prime, n1, n2, colMu, vals7.2.2.2.2.2.2.2.2]
  norm_num [pp]

/-- R3: the R1+R2 closure theorem applies to the instance. -/
theorem instance7 {P : Finset (Fin 10) → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w7) :
    Pr P X7.Final ≤ 841 / 10000 :=
  ((TwoLevelC.closure_treesCG treeHyp7).2 hP hLS).trans U_eval7.le

/-- The features asked for in R3. (i) The outer tree has a check node (`tB7` is a node with
`K = 2`). (ii) At attempt 0, the partner's measurement event `1` (column 0) and the
survivor's latest-step event `0` (column 0) have cones that share a physical source, and the
measurement cone meets the survivor's latest-step sources at column 0. (iii) The measurement
event is the rejecting event, a fault on the shared source causes rejection, and the same fault
dirties the survivor's latest step. (iv) The rejecting cone is NOT inside `St0`, so stage 6's
hypothesis G2.5 fails here. (v) The program consumes an inner ancilla. -/
theorem features7 :
    (∃ x np l r, tB7 = .node x np l r ∧ np.K = 2) ∧
    (1 : Fin 9) ∈ oc7.measE [] 0 0 ∧ (0 : Fin 9) ∈ oc7.leafDlE [(false, 0)] false 0 ∧
    ¬ Disjoint (X7.RegE 1) (X7.RegE 0) ∧ ¬ Disjoint (X7.RegE 1) (oc7.leafL [(false, 0)] 0) ∧
    (1 : Fin 9) ∈ oc7.rejE [] 0 ∧ ({0} : Finset (Fin 10)) ∈ oc7.R [] 0 ∧
    ({0} : Finset (Fin 10)) ∈ (oc7.ph ev7).leafDl [(false, 0)] false 0 ∧
    ¬ (X7.RegE 1 ⊆ oc7.St0 [] 0) ∧
    X7.anc1 8 = [()] := by
  refine ⟨⟨false, np7, lS, lP, rfl, rfl⟩, by decide, by decide, ?_, ?_, by decide, ?_, ?_, ?_,
    by simp [X7, ancE]⟩
  · rw [RegE7 (by decide), RegE7 (by decide), LocE1, LocE0]; decide
  · rw [RegE7 (by decide), LocE1]; decide
  · refine mem_anyEv.mpr ⟨1, by decide, mem_coneBad.mpr (Or.inr ?_)⟩
    exact NV6.dirt_pos (c := 0) ⟨0, by decide, by decide⟩
  · refine mem_anyEv.mpr ⟨0, by decide, mem_coneBad.mpr (Or.inr ?_)⟩
    exact NV6.dirt_pos (c := 0) ⟨0, by decide, by decide⟩
  · rw [RegE7 (by decide), LocE1]; decide

/-- Nonemptiness: the final event and the program event's failure event are nonempty. -/
theorem nonempty7 : ({8} : Finset (Fin 10)) ∈ X7.Final ∧ ({8} : Finset (Fin 10)) ∈ X7.Fail 8 ∧
    ({9} : Finset (Fin 10)) ∈ X7.Fail 8 := by
  have h8 : ({8} : Finset (Fin 10)) ∈ ev7 8 :=
    mem_coneBad.mpr (Or.inr (NV6.dirt_pos (c := 0) ⟨8, by decide, by decide⟩))
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨(), ?_⟩⟩, h8, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h8⟩
  · refine mem_coneBad.mpr (Or.inr (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr ⟨(), by simp [ancE], ?_⟩⟩⟩))
    simp [D1E]

end NV7

#print axioms NV7.treeHyp7
#print axioms NV7.U_eval7
#print axioms NV7.instance7
#print axioms NV7.features7
#print axioms NV7.nonempty7

end FTQC
