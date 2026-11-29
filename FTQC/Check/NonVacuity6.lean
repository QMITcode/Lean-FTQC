/-
Stage 6, G5: a non-vacuity instance of the reassembled closure theorem (G3, tree form
`closure_treesC`) in which two inner decoding events of the SAME column genuinely share a
physical source, and in which the program's column-0 cone also meets the latest-step
sources of the consumed outer ancilla at column 0. The bound is evaluated exactly.

Physical sources `Fin 4`, every weight `p = 1/100`:
  0: shared by the program's inner events 0 and 1 (column 0);
  1: the program's inner event 2 (column 1);
  2: the old region of the outer ancilla (raw-preparation event 3, old dirt at column 1);
  3: the latest-step sources of the outer ancilla at column 0 (raw-preparation event 4, last
     dirt at column 0); ALSO in the cone of the program's inner event 1.
Inner events `Fin 5`, one inner coordinate, radius `t1 = 0`, no inner ancillas:
  locations 0: {0}, 1: {0, 3}, 2: {1}, 3: {2}, 4: {3}.
Outer: two columns, radius `t2 = 1`, one outer event consuming one outer ancilla, which is the
root (a leaf, i.e. a raw preparation) of a physical-level shared tree (G2).
Then `U = 8 p² = 1/1250` (`U_eval6`), and `Pr[Final] ≤ 1/1250` for every local-stochastic law
(`instance6`). The cones of inner events 0 and 1 are NOT disjoint (`sharing6`), so hypothesis
H9 of stage 5 fails for this instance.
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

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace NV6

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns

/-! ### Generic evaluation lemmas -/

section Gen

lemma multiMu_single {C P : Type*} [DecidableEq C] (mu : P → Finset C → ℝ) (j : P)
    (A : Finset C) : multiMu mu [j] A = prime (mu j) A := by
  show ∑ A' ∈ A.powerset, prime (mu j) A' * multiMu mu [] (A \ A') = prime (mu j) A
  rw [Finset.sum_eq_single A]
  · simp [multiMu]
  · intro A' hA' hne
    have h : A \ A' ≠ ∅ := fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hA')
      (Finset.sdiff_eq_empty_iff_subset.mp h))
    simp [multiMu, h]
  · intro h; exact absurd (Finset.mem_powerset_self A) h

lemma multiMu_pair {C P : Type*} [DecidableEq C] (mu : P → Finset C → ℝ) (i j : P)
    (A : Finset C) :
    multiMu mu [i, j] A = ∑ A' ∈ A.powerset, prime (mu i) A' * prime (mu j) (A \ A') := by
  show ∑ A' ∈ A.powerset, prime (mu i) A' * multiMu mu [j] (A \ A') = _
  simp only [multiMu_single]

lemma coneW_nil {S C Q : Type*} [DecidableEq S] [Fintype S] [DecidableEq C] [Fintype C]
    [DecidableEq Q] (w : S → ℝ) (Loc : C → Finset S) (pi : Q → ℝ) (mu : Q → Finset C → ℝ)
    (t : ℕ) : coneW w Loc ([] : List Q) pi mu t =
      ∑ A ∈ powersetCard (t + 1) (univ : Finset C), locMu w Loc A := by
  unfold coneW coneTail
  simp only [List.toFinset_nil, Finset.sum_empty, zero_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hne : A ≠ ∅ := by
    intro h
    have := (Finset.mem_powersetCard.mp hA).2
    rw [h] at this
    simp at this
  show multiMu (oMu w Loc mu) [none] A = _
  rw [multiMu_single]
  show prime (locMu w Loc) A = locMu w Loc A
  simp [prime, hne]

lemma progW_single {C ι Q : Type*} [DecidableEq C] [Fintype C] [DecidableEq Q] (v : ι → ℝ) (inner : C → Finset ι) (b : Q) (mu : Q → Finset C → ℝ)
    (t : ℕ) : progW v inner [b] mu t =
      ∑ A ∈ powersetCard (t + 1) (univ : Finset C),
        ∑ A' ∈ A.powerset, prime (colMu v inner) A' * prime (mu b) (A \ A') := by
  unfold progW
  refine Finset.sum_congr rfl fun A _ => ?_
  show multiMu (pMu (colMu v inner) mu) [none, some b] A = _
  rw [multiMu_pair]
  rfl

lemma dirt_pos {S C Q : Type*} [DecidableEq S] [Fintype S] [DecidableEq C] [Fintype C]
    [DecidableEq Q] {Loc : C → Finset S} {anc : List Q} {D : Q → C → Finset (Finset S)}
    {F : Finset S} {c : C} (h : ∃ s ∈ Loc c, s ∈ F) : 0 < (dirtSet Loc anc D F).card :=
  Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩⟩

lemma one_lt_filter {α : Type*} [Fintype α] {p : α → Prop} {inst : DecidablePred p} {a b : α}
    (ha : p a) (hb : p b) (hab : a ≠ b) : 1 < (@Finset.filter α p inst univ).card :=
  Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, b,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hab⟩

end Gen

/-! ### The instance -/

noncomputable def pp : ℝ := 1 / 100
lemma pp_nonneg : 0 ≤ pp := by norm_num [pp]

noncomputable def w6 : Fin 4 → ℝ := fun _ => pp

/-- locations of the inner events (one inner coordinate) -/
def LocE : Fin 5 → Finset (Fin 4) := ![{0}, {0, 3}, {1}, {2}, {3}]

def J1E : Empty → Finset (Finset (Fin 4)) := fun q => q.elim
def D1E : Empty → Fin 1 → Finset (Finset (Fin 4)) := fun q => q.elim
def R1E : Empty → Finset (Fin 4) := fun q => q.elim
def pi1E : Empty → ℝ := fun q => q.elim
def mu1E : Empty → Finset (Fin 1) → ℝ := fun q => q.elim

/-- bad events of the inner events -/
def ev6 (e : Fin 5) : Finset (Finset (Fin 4)) :=
  coneBad J1E D1E (fun _ => LocE e) ([] : List Empty) 0
/-- their weights -/
noncomputable def v6 (e : Fin 5) : ℝ := coneW w6 (fun _ => LocE e) ([] : List Empty) pi1E mu1E 0

/-- the outer purification tree is a single raw preparation at position `[]` -/
def oc6 : OCone (Fin 4) (Fin 5) (Fin 2) where
  leafT p := if p = [] then {2} else ∅
  leafL p c := if p = [] ∧ c = 0 then {3} else ∅
  St0 _ _ := ∅
  Src _ _ _ := ∅
  leafJE _ _ := ∅
  leafDoE _ _ c := if c = 1 then {3} else ∅
  leafDlE _ _ c := if c = 0 then {4} else ∅
  measE _ _ _ := ∅
  freshE _ _ _ _ := ∅
  rejE _ _ := ∅
  R _ _ := ∅

noncomputable def muL (s : Bool) (A A' : Finset (Fin 2)) : ℝ :=
  colMu v6 (oc6.leafDoE [] s) A * colMu v6 (oc6.leafDlE [] s) A'

noncomputable def tB6 : TTree (Fin 2) := .leaf (fun _ => 0) muL

def ColC (c : Fin 2) : Finset (Fin 4) := if c = 0 then {0, 3} else {1}
def innerC (c : Fin 2) : Finset (Fin 5) := if c = 0 then {0, 1} else {2}

noncomputable def X6 : TwoLevelC (Fin 4) (Fin 1) (Fin 2) (Fin 5) Empty Unit Unit where
  R1 := R1E
  J1 := J1E
  D1 := D1E
  pi1 := pi1E
  mu1 := mu1E
  Loc1 := fun e _ => LocE e
  anc1 := fun _ => []
  Fail := fun e => univ.filter (fun F => ∃ s ∈ LocE e, s ∈ F)
  t1 := 0
  T2 := fun _ => oldT (oc6.ph ev6) tB6 []
  L2 := fun _ => lastT (oc6.ph ev6) tB6 []
  J2 := fun _ => (blkT (oc6.ph ev6) tB6 []).1 false
  D2 := fun _ c => (blkT (oc6.ph ev6) tB6 []).2.1 false c ∪ (blkT (oc6.ph ev6) tB6 []).2.2 false c
  pi2 := fun _ => (numsT tB6).1 false
  mu2 := fun _ => wholeMu ((numsT tB6).2 false)
  inner2 := fun _ => innerC
  Col := fun _ => ColC
  anc2 := fun _ => [()]
  Exc := fun _ => univ.filter (fun F => ((0 : Fin 4) ∈ F ∨ (3 : Fin 4) ∈ F) ∧
    ((1 : Fin 4) ∈ F ∨ (2 : Fin 4) ∈ F))
  t2 := 1
  del2 := univ

lemma RegE6 (e : Fin 5) : X6.RegE e = LocE e := by
  ext x
  simp [TwoLevelC.RegE, X6]

lemma v6_eq (e : Fin 5) : v6 e = ∑ x ∈ LocE e, w6 x := by
  have h1 : powersetCard 1 (univ : Finset (Fin 1)) = {{0}} := by decide
  unfold v6
  rw [coneW_nil, h1, Finset.sum_singleton]
  simp [locMu]

lemma v6_nonneg (e : Fin 5) : 0 ≤ v6 e := by
  rw [v6_eq]; exact Finset.sum_nonneg fun _ _ => pp_nonneg

lemma hbase6 : ∀ a b : SAddr (Fin 2), a ≠ b →
    Disjoint ((oc6.ph ev6).base a) ((oc6.ph ev6).base b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x ha hb
  cases a <;> cases b <;> simp only [TPhys.base, OCone.ph, oc6] at ha hb <;>
    (try split_ifs at ha hb) <;> simp_all

lemma good6 : GoodC oc6 X6.ev1 X6.RegE (X6.v w6) tB6 [] := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · intro s; simp [oc6]
  · intro s A A' _ _; exact le_rfl
  · intro s e he; simp [oc6] at he
  · intro s c e he
    rw [RegE6]
    simp only [oc6] at he ⊢
    split_ifs at he with h
    · rw [Finset.mem_singleton.mp he]; decide
    · simp at he
  · intro s c c' hcc
    simp only [oc6]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hcc
    · simp
    · simp
    · simp
  · intro s c e he
    rw [RegE6]
    simp only [oc6] at he ⊢
    split_ifs at he with h
    · rw [Finset.mem_singleton.mp he, h]; decide
    · simp at he

theorem treeHyp6 : X6.TreeHyp w6 (fun q => q.elim) (fun q => q.elim) (fun q => q.elim)
    (fun _ => tB6) (fun _ => oc6) (fun _ => false) where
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
  E_locanc := fun _ a ha => by simp [X6] at ha
  E_ancdisj := fun _ a ha => by simp [X6] at ha
  E_D1 := fun e F hF => Or.inr (dirt_pos (c := 0) (Finset.mem_filter.mp hF).2)
  B_base := fun _ => hbase6
  B_adm := fun _ => ⟨fun _ => le_rfl, fun s A A' =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun e _ => v6_nonneg e)
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun e _ => v6_nonneg e)⟩
  B_good := fun _ => good6
  eT2 := fun _ => rfl
  eL2 := fun _ => rfl
  eJ2 := fun _ => rfl
  eD2 := fun _ => rfl
  epi2 := fun _ => rfl
  emu2 := fun _ => rfl
  O_nodup := fun _ => List.nodup_singleton ()
  O_ancdisj := fun _ a _ b _ h => absurd (Subsingleton.elim a b) h
  O_cone := fun o c e he => by
    rw [RegE6]
    have key : ∀ c : Fin 2, ∀ e : Fin 5, e ∈ innerC c → LocE e ⊆ ColC c := by decide
    exact key c e he
  O_coldisj := fun o c c' h => by
    have key : ∀ c c' : Fin 2, c ≠ c' → Disjoint (ColC c) (ColC c') := by decide
    exact key c c' h
  O_oldcol := fun o b _ c => by
    have key : ∀ c : Fin 2,
        Disjoint (ColC c) (if ([] : TPos) = [] then ({2} : Finset (Fin 4)) else ∅) := by decide
    exact key c
  O_lastcol := fun o b _ c c' h => by
    have key : ∀ c c' : Fin 2, c ≠ c' →
        Disjoint (ColC c) (if ([] : TPos) = [] ∧ c' = 0 then ({3} : Finset (Fin 4)) else ∅) := by
      decide
    exact key c c' h
  O_del := fun _ _ _ => Finset.mem_univ _
  O_D1 := fun o F hF => by
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hF).2
    refine Or.inr (one_lt_filter (a := (0 : Fin 2)) (b := 1) ?_ ?_ (by decide))
    · refine Or.inl ⟨1, (show (1 : Fin 5) ∈ innerC 0 by decide),
        Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
      rcases h0 with h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨3, by decide, h⟩
    · rcases h1 with h | h
      · exact Or.inl ⟨2, (show (2 : Fin 5) ∈ innerC 1 by decide), Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨1, by decide, h⟩⟩)⟩
      · refine Or.inr ⟨(), List.mem_singleton_self _, ?_⟩
        show F ∈ anyEv ev6 (oc6.leafDoE [] false 1) ∪ anyEv ev6 (oc6.leafDlE [] false 1)
        refine Finset.mem_union_left _ (mem_anyEv.mpr ⟨3, by decide, ?_⟩)
        exact mem_coneBad.mpr (Or.inr (dirt_pos (c := 0) ⟨2, by decide, h⟩))

/-! ### Exact evaluation of the bound -/

lemma sum_ps_univ2 (f : Finset (Fin 2) → ℝ) :
    ∑ A ∈ (univ : Finset (Fin 2)).powerset, f A = f ∅ + f {0} + f {1} + f univ := by
  rw [show (univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, univ} by decide]
  rw [Finset.sum_insert (show (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, univ} : Finset (Finset (Fin 2)))
      by decide),
    Finset.sum_insert (show ({0} : Finset (Fin 2)) ∉ ({{1}, univ} : Finset (Finset (Fin 2)))
      by decide),
    Finset.sum_insert (show ({1} : Finset (Fin 2)) ∉ ({univ} : Finset (Finset (Fin 2)))
      by decide),
    Finset.sum_singleton]
  ring

lemma sum_ps_single2 (i : Fin 2) (f : Finset (Fin 2) → ℝ) :
    ∑ A ∈ ({i} : Finset (Fin 2)).powerset, f A = f ∅ + f {i} := by
  have h : ({i} : Finset (Fin 2)).powerset = {∅, {i}} := by revert i; decide
  rw [h, Finset.sum_pair (Finset.singleton_ne_empty i).symm]

lemma LocE0 : LocE 0 = {0} := rfl
lemma LocE1 : LocE 1 = {0, 3} := rfl
lemma LocE2 : LocE 2 = {1} := rfl
lemma LocE3 : LocE 3 = {2} := rfl
lemma LocE4 : LocE 4 = {3} := rfl

lemma vals : v6 0 = pp ∧ v6 1 = 2 * pp ∧ v6 2 = pp ∧ v6 3 = pp ∧ v6 4 = pp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [v6_eq, LocE0, Finset.sum_singleton]; rfl
  · rw [v6_eq, LocE1, Finset.sum_pair (by decide)]; simp only [w6]; ring
  · rw [v6_eq, LocE2, Finset.sum_singleton]; rfl
  · rw [v6_eq, LocE3, Finset.sum_singleton]; rfl
  · rw [v6_eq, LocE4, Finset.sum_singleton]; rfl

lemma colMu_empty {C ι : Type*} [DecidableEq C] (v : ι → ℝ) (E : C → Finset ι) :
    colMu v E ∅ = 1 := by simp [colMu]

lemma univ2_ne : (univ : Finset (Fin 2)) ≠ ∅ := by decide

lemma cDo (s : Bool) : colMu v6 (oc6.leafDoE [] s) {0} = 0 ∧
    colMu v6 (oc6.leafDoE [] s) {1} = pp ∧ colMu v6 (oc6.leafDoE [] s) univ = 0 ∧
    colMu v6 (oc6.leafDlE [] s) {0} = pp ∧ colMu v6 (oc6.leafDlE [] s) {1} = 0 ∧
    colMu v6 (oc6.leafDlE [] s) univ = 0 := by
  obtain ⟨-, -, -, h3, h4⟩ := vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [colMu, oc6, Fin.prod_univ_two, h3, h4]

lemma whole6 (s : Bool) : wholeMu (muL s) {0} = pp ∧ wholeMu (muL s) {1} = pp ∧
    wholeMu (muL s) univ = pp * pp := by
  obtain ⟨d0, d1, du, l0, l1, lu⟩ := cDo s
  have sd0 : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have sd1 : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold wholeMu; rw [sum_ps_single2]
    simp [prime2, muL, d0, l0, colMu_empty]
  · unfold wholeMu; rw [sum_ps_single2]
    simp [prime2, muL, d1, l1, colMu_empty]
  · unfold wholeMu; rw [sum_ps_univ2]
    simp [prime2, muL, sd0, sd1, d0, d1, du, l0, l1, lu, colMu_empty, univ2_ne]

lemma col6 : colMu v6 innerC {0} = 3 * pp ∧ colMu v6 innerC {1} = pp ∧
    colMu v6 innerC univ = 3 * pp * pp := by
  obtain ⟨h0, h1, h2, -, -⟩ := vals
  have i0 : innerC 0 = {0, 1} := rfl
  have i1 : innerC 1 = {2} := rfl
  have s0 : ∑ e ∈ innerC 0, v6 e = 3 * pp := by
    rw [i0, Finset.sum_pair (by decide), h0, h1]; ring
  have s1 : ∑ e ∈ innerC 1, v6 e = pp := by rw [i1, Finset.sum_singleton, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [colMu, Finset.prod_singleton, s0]
  · rw [colMu, Finset.prod_singleton, s1]
  · rw [colMu, Fin.prod_univ_two, s0, s1]

/-- The final bound of the instance: `U = 8 p² = 1/1250`. -/
theorem U_eval6 : X6.U w6 = 1 / 1250 := by
  obtain ⟨c0, c1, cu⟩ := col6
  obtain ⟨m0, m1, mu⟩ := whole6 false
  have pc : powersetCard 2 (univ : Finset (Fin 2)) = {univ} := by decide
  have sd0 : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have sd1 : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
  show (∑ b ∈ (univ : Finset Unit), (0 : ℝ)) +
    ∑ o : Unit, progW v6 innerC [()] (fun _ => wholeMu (muL false)) 1 = 1 / 1250
  rw [progW_single, pc, Finset.sum_singleton, sum_ps_univ2]
  simp [prime, sd0, sd1, c0, c1, cu, m0, m1, mu, univ2_ne]
  norm_num [pp]

/-- G5: the reassembled closure theorem applies to the instance. -/
theorem instance6 {P : Finset (Fin 4) → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w6) :
    Pr P X6.Final ≤ 1 / 1250 :=
  ((TwoLevelC.closure_treesC treeHyp6).2 hP hLS).trans U_eval6.le

/-- Genuine sharing: the cones of the inner events 0 and 1, both of column 0, meet (so H9 of
stage 5 fails), and the column set of column 0 meets the latest-step sources of the consumed
outer ancilla at column 0. -/
theorem sharing6 : ¬ Disjoint (X6.RegE 0) (X6.RegE 1) ∧
    (0 : Fin 5) ∈ X6.inner2 () 0 ∧ (1 : Fin 5) ∈ X6.inner2 () 0 ∧
    ¬ Disjoint (X6.Col () 0) (X6.L2 () 0) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [RegE6, RegE6]; decide
  · show ¬ Disjoint (ColC 0) (if ([] : TPos) = [] ∧ (0 : Fin 2) = 0 then ({3} : Finset (Fin 4))
      else ∅)
    decide

/-- Nonemptiness: the final event, the failure events of inner events 0 and 1 (through the
shared source 0), and the outer ancilla's dirt at both columns are nonempty. -/
theorem nonempty6 : ({0, 1} : Finset (Fin 4)) ∈ X6.Final ∧
    ({0} : Finset (Fin 4)) ∈ X6.Fail 0 ∧ ({0} : Finset (Fin 4)) ∈ X6.Fail 1 ∧
    ({3} : Finset (Fin 4)) ∈ X6.D2 () 0 ∧ ({2} : Finset (Fin 4)) ∈ X6.D2 () 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨(), ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by decide, by decide⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by decide, by decide⟩⟩
  · show {3} ∈ anyEv ev6 (oc6.leafDoE [] false 0) ∪ anyEv ev6 (oc6.leafDlE [] false 0)
    refine Finset.mem_union_right _ (mem_anyEv.mpr ⟨4, by decide, ?_⟩)
    exact mem_coneBad.mpr (Or.inr (dirt_pos (c := 0) ⟨3, by decide, by decide⟩))
  · show {2} ∈ anyEv ev6 (oc6.leafDoE [] false 1) ∪ anyEv ev6 (oc6.leafDlE [] false 1)
    refine Finset.mem_union_left _ (mem_anyEv.mpr ⟨3, by decide, ?_⟩)
    exact mem_coneBad.mpr (Or.inr (dirt_pos (c := 0) ⟨2, by decide, by decide⟩))

end NV6

#print axioms NV6.treeHyp6
#print axioms NV6.U_eval6
#print axioms NV6.instance6
#print axioms NV6.sharing6
#print axioms NV6.nonempty6

end FTQC
