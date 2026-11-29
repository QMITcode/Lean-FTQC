/-
Stage 11N, part 3: the skeleton of the circuit model and the new bound.

`SkeletonK T X w tA sA tB sB` is `Skeleton1` (stage 8b) with the shape table `T : KTab` as a
parameter: the program columns have the shapes `T.colEv`, and the outer ancillas are the trees
`zero2K T` / `plus2K T`. Every field is a deterministic counting statement about the program:
per event, the cardinality of `X.Loc1 e i` and the numbers of |+> / |0> readings in `X.anc1 e`,
all of the event's sector. Then (`TreeHypR`, stage 10A):
* `steane_U_eqT : X.U w = UqT T` for every table;
* `steane_two_level_T : Pr P X.Final ≤ UqT T`;
* `steane_U_eqK`, `steane_two_level_K`: for the circuit-model table `tabK`,
  `Pr P X.Final ≤ 3450 / 10^15` (`UqK = 3.449168e-12`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance
import FTQC.Steane.SteaneInstance2
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Steane.SteaneK
import FTQC.Steane.SteaneKGood

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace SteaneK

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns CardForms Steane

section Skel

variable {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]

/-- **The combinatorial skeleton of the circuit model** for the shape table `T` (one program
with sector-tagged readings; outer events `Fin 4`: 0 X ec2, 1 Z ec2, 2 X out, 3 Z out). -/
structure SkeletonK (T : KTab) (X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)) (w : S → ℝ)
    (tA : Q1 → NTree (Fin 7)) (sA : Q1 → Bool) (tB : Q2 → TTreeG (Fin 7)) (sB : Q2 → Bool) where
  /-- kind of the physical inner ancilla of a reading: `true` = |+>, `false` = |0> -/
  k1 : Q1 → Bool
  /-- kind of the physical outer ancilla of a reading: `true` = |+>_L, `false` = |0>_L -/
  k2 : Q2 → Bool
  /-- enumeration of the inner events of column `c` of outer event `o` -/
  ev : (o : Fin 4) → Fin 7 → (Fin (T.colEv (osec o) (okind o)).length ↪ ι)
  w_eq : ∀ x, w x = 1 / 10 ^ 6
  tA_eq : ∀ q, tA q = if k1 q then plusT else zeroT
  tB_eq : ∀ q, tB q = if k2 q then plus2K T else zero2K T
  t1_eq : X.t1 = 1
  t2_eq : X.t2 = 1
  inner_eq : ∀ o c, X.inner2 o c = univ.map (ev o c)
  /-- locations of the `j`-th event of column `c` of outer event `o` -/
  ev_loc : ∀ o c j i, (X.Loc1 (ev o c j) i).card = ((T.colEv (osec o) (okind o)).get j).1
  /-- its consumed readings are all of the sector of `o` ... -/
  ev_sec : ∀ o c j, ∀ a ∈ X.anc1 (ev o c j), sA a = osec o
  /-- ... with the prescribed numbers of |+> and |0> -/
  ev_plus : ∀ o c j, ((X.anc1 (ev o c j)).map k1).count true =
    ((T.colEv (osec o) (okind o)).get j).2.1
  ev_zero : ∀ o c j, ((X.anc1 (ev o c j)).map k1).count false =
    ((T.colEv (osec o) (okind o)).get j).2.2
  /-- consumed outer readings of outer event `o`: all of its sector, prescribed counts -/
  anc2_sec : ∀ o, ∀ b ∈ X.anc2 o, sB b = osec o
  anc2_plus : ∀ o, ((X.anc2 o).map k2).count true = (anc2K (osec o) (okind o)).1
  anc2_zero : ∀ o, ((X.anc2 o).map k2).count false = (anc2K (osec o) (okind o)).2
  /-- delivered readings: (|+>_L, X) once, (|0>_L, X) twice, (|+>_L, Z) once, (|0>_L, Z) twice -/
  del_pX : (X.del2.filter (fun b => (k2 b, sB b) = (true, false))).card = 1
  del_zX : (X.del2.filter (fun b => (k2 b, sB b) = (false, false))).card = 2
  del_pZ : (X.del2.filter (fun b => (k2 b, sB b) = (true, true))).card = 1
  del_zZ : (X.del2.filter (fun b => (k2 b, sB b) = (false, true))).card = 2

end Skel

section MainK

variable {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]
  {X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)} {w : S → ℝ}
  {tA : Q1 → NTree (Fin 7)} {sA : Q1 → Bool} {phA : Q1 → Phys S (Fin 7)}
  {tB : Q2 → TTreeG (Fin 7)} {sB : Q2 → Bool} {oc : Q2 → OConeR S ι (Fin 7)} {T : KTab}

lemma v_eqK (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) (j : Fin (T.colEv (osec o) (okind o)).length) :
    X.v w (hS.ev o c j) = (vS ((T.colEv (osec o) (okind o)).get j) (osec o) : ℝ) :=
  v_shape hS.w_eq hS.t1_eq (innerNums_of hT hS.tA_eq) (hT.E_nodup _) (hS.ev_loc o c j)
    (hS.ev_sec o c j) (hS.ev_plus o c j) (hS.ev_zero o c j)

lemma col_sumK (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) :
    ∑ e ∈ X.inner2 o c, X.v w e = (betaK T (osec o) (okind o) : ℝ) := by
  rw [hS.inner_eq o c, Finset.sum_map]
  rw [Finset.sum_congr rfl fun j _ => v_eqK hS hT o c j]
  rw [sum_fin_get (T.colEv (osec o) (okind o)) (fun e => (vS e (osec o) : ℝ))]
  unfold betaK
  push_cast
  rw [List.map_map]
  rfl

lemma pi2_eqK (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (b : Q2) :
    X.pi2 b = ((outerNK T (hS.k2 b)).1 (sB b) : ℝ) := by
  rw [hT.epi2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2K_eq, numsTG_pi, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2K_eq, numsTG_pi, Fintype.card_fin]; rfl

lemma mu2_eqK (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (b : Q2) :
    IsCard (X.mu2 b) (wholeQ ((outerNK T (hS.k2 b)).2 (sB b))) := by
  intro A
  rw [hT.emu2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2K_eq, wholeMu_numsTG, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2K_eq, wholeMu_numsTG, Fintype.card_fin]; rfl

lemma ev_eqK (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (o : Fin 4) :
    progW (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2 = (evWK T (osec o) (okind o) : ℝ) := by
  rw [hS.t2_eq, progW_eq (col_sumK hS hT o) (fun b => wholeQ ((outerNK T (hS.k2 b)).2 (osec o)))
    (fun b hb => by have h := mu2_eqK hS hT b; rw [hS.anc2_sec o b hb] at h; exact h) 1,
    Fintype.card_fin]
  have hp := perm_kinds (hS.anc2_plus o) (hS.anc2_zero o)
  unfold evWK
  congr 1
  rw [show (X.anc2 o).map (fun b => wholeQ ((outerNK T (hS.k2 b)).2 (osec o))) =
    ((X.anc2 o).map hS.k2).map (fun b => wholeQ ((outerNK T b).2 (osec o))) by rw [List.map_map]; rfl]
  exact progWQ_perm 7 _ (hp.map _) 1

/-- **`U` of the circuit model is the explicit rational `UqT T`** (any shape table `T`). -/
theorem steane_U_eqT (hS : SkeletonK T X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) :
    X.U w = ((UqT T : ℚ) : ℝ) := by
  unfold TwoLevelC.U
  rw [Finset.sum_congr rfl fun b _ => pi2_eqK hS hT b,
    del_sum4 X.del2 (fun b => (hS.k2 b, sB b)) (fun k => ((outerNK T k.1).1 k.2 : ℝ))]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    hS.del_pX, hS.del_zX, hS.del_pZ, hS.del_zZ]
  rw [Fin.sum_univ_four, ev_eqK hS hT 0, ev_eqK hS hT 1, ev_eqK hS hT 2, ev_eqK hS hT 3]
  have e0 : osec 0 = false ∧ okind 0 = 0 := ⟨by decide, by decide⟩
  have e1 : osec 1 = true ∧ okind 1 = 0 := ⟨by decide, by decide⟩
  have e2 : osec 2 = false ∧ okind 2 = 1 := ⟨by decide, by decide⟩
  have e3 : osec 3 = true ∧ okind 3 = 1 := ⟨by decide, by decide⟩
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  unfold UqT UsecK outerNK
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

/-- the bound for any table -/
theorem steane_two_level_T (hS : SkeletonK T X w tA sA tB sB)
    (hT : X.TreeHypR w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ ((UqT T : ℚ) : ℝ) := by
  have h := (TwoLevelC.closure_treesR hT).2 hP hLS
  rwa [steane_U_eqT hS hT] at h

/-- **`U` of the circuit model (`tabK`, `K2 = 3`) is `UqK`.** -/
theorem steane_U_eqK (hS : SkeletonK tabK X w tA sA tB sB)
    (hT : X.TreeHypR w tA phA sA tB oc sB) : X.U w = ((UqK : ℚ) : ℝ) :=
  steane_U_eqT hS hT

/-- **THE TWO-LEVEL STEANE BOUND OF THE CIRCUIT MODEL** (retry-inflated cones, `K2 = 3`,
`K1 = 4`, weights `10^-6`): `Pr P X.Final ≤ 3450 / 10^15` (exactly `≤ UqK = 3.449168e-12`). -/
theorem steane_two_level_K (hS : SkeletonK tabK X w tA sA tB sB)
    (hT : X.TreeHypR w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ 3450 / 10 ^ 15 := by
  have h := (TwoLevelC.closure_treesR hT).2 hP hLS
  rw [steane_U_eqK hS hT] at h
  have h2 : ((UqK : ℚ) : ℝ) ≤ ((3450 / 10 ^ 15 : ℚ) : ℝ) := Rat.cast_le.mpr UqK_le
  have h3 : ((3450 / 10 ^ 15 : ℚ) : ℝ) = 3450 / 10 ^ 15 := by push_cast; ring
  rw [h3] at h2
  exact h.trans h2

end MainK

end SteaneK

#print axioms SteaneK.steane_U_eqT
#print axioms SteaneK.steane_two_level_T
#print axioms SteaneK.steane_U_eqK
#print axioms SteaneK.steane_two_level_K

end FTQC
