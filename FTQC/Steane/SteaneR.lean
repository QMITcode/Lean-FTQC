/-
Stage 10A: the two-level Steane evaluation for the RELAXED closure theorem
`TwoLevelC.closure_treesR` (hypotheses `TreeHypR`). Parallel to `SteaneInstance2.lean`: the
evaluation of `U` uses only the number fields `epi1, emu1, epi2, emu2` and `E_nodup` of the
hypotheses, which `TreeHypR` has with the same statements as `TreeHypG`; the proofs below are
those of `SteaneInstance2.lean` with `TreeHypG` replaced by `TreeHypR`. The skeleton
`Skeleton1`, the rational `Uq` and its bound `Uq_le` are reused unchanged.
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

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace Steane

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns CardForms

section MainR

variable {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]
  {X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)} {w : S → ℝ}
  {tA : Q1 → NTree (Fin 7)} {sA : Q1 → Bool} {phA : Q1 → Phys S (Fin 7)}
  {tB : Q2 → TTreeG (Fin 7)} {sB : Q2 → Bool} {oc : Q2 → OConeR S ι (Fin 7)}

lemma pi1_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (a : Q1) :
    X.pi1 a = ((innerN (hS.k1 a)).1 (sA a) : ℝ) := by
  rw [hT.epi1 a, hS.tA_eq a]
  cases hS.k1 a
  · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_pi, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plusT_eq, numsN_pi, Fintype.card_fin]; rfl

lemma mu1_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (a : Q1) :
    IsCard (X.mu1 a) ((innerN (hS.k1 a)).2 (sA a)) := by
  intro A
  rw [hT.emu1 a, hS.tA_eq a]
  cases hS.k1 a
  · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_mu, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plusT_eq, numsN_mu, Fintype.card_fin]; rfl

/-- the weight of the `j`-th event of column `c` of outer event `o`: its readings are all of
the sector of `o`, so it is `vbar` of its shape in that sector -/
lemma v_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) (j : Fin (colEv (osec o) (okind o)).length) :
    X.v w (hS.ev o c j) = (vS ((colEv (osec o) (okind o)).get j) (osec o) : ℝ) := by
  unfold TwoLevelC.v
  rw [hS.t1_eq]
  have hw : ∀ x, w x = ((pQ : ℚ) : ℝ) := fun x => by rw [hS.w_eq x, ← p_eq]; rfl
  rw [coneW_eq hw (hS.ev_loc o c j) (hT.E_nodup _) (fun a => (innerN (hS.k1 a)).1 (osec o))
    (fun a => (innerN (hS.k1 a)).2 (osec o))
    (fun a ha => by rw [pi1_eqR hS hT a, hS.ev_sec o c j a ha])
    (fun a ha => by have h := mu1_eqR hS hT a; rw [hS.ev_sec o c j a ha] at h; exact h) 1,
    Fintype.card_fin]
  have hp := perm_kinds (hS.ev_plus o c j) (hS.ev_zero o c j)
  unfold vS vbar
  congr 1
  rw [show (X.anc1 (hS.ev o c j)).map (fun a => (innerN (hS.k1 a)).1 (osec o)) =
      ((X.anc1 (hS.ev o c j)).map hS.k1).map (fun b => (innerN b).1 (osec o)) by rw [List.map_map]; rfl,
    show (X.anc1 (hS.ev o c j)).map (fun a => (innerN (hS.k1 a)).2 (osec o)) =
      ((X.anc1 (hS.ev o c j)).map hS.k1).map (fun b => (innerN b).2 (osec o)) by rw [List.map_map]; rfl]
  exact coneWQ_perm 7 _ pQ (hp.map _) (hp.map _) 1

lemma col_sumR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) :
    ∑ e ∈ X.inner2 o c, X.v w e = (betaQ (osec o) (okind o) : ℝ) := by
  rw [hS.inner_eq o c, Finset.sum_map]
  rw [Finset.sum_congr rfl fun j _ => v_eqR hS hT o c j]
  rw [sum_fin_get (colEv (osec o) (okind o)) (fun e => (vS e (osec o) : ℝ))]
  unfold betaQ
  push_cast
  rw [List.map_map]
  rfl

lemma pi2_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (b : Q2) :
    X.pi2 b = ((outerN (hS.k2 b)).1 (sB b) : ℝ) := by
  rw [hT.epi2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2T_eq, numsTG_pi, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2T_eq, numsTG_pi, Fintype.card_fin]; rfl

lemma mu2_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (b : Q2) :
    IsCard (X.mu2 b) (wholeQ ((outerN (hS.k2 b)).2 (sB b))) := by
  intro A
  rw [hT.emu2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2T_eq, wholeMu_numsTG, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2T_eq, wholeMu_numsTG, Fintype.card_fin]; rfl

lemma ev_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) (o : Fin 4) :
    progW (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2 = (evW (osec o) (okind o) : ℝ) := by
  rw [hS.t2_eq, progW_eq (col_sumR hS hT o) (fun b => wholeQ ((outerN (hS.k2 b)).2 (osec o)))
    (fun b hb => by have h := mu2_eqR hS hT b; rw [hS.anc2_sec o b hb] at h; exact h) 1,
    Fintype.card_fin]
  have hp := perm_kinds (hS.anc2_plus o) (hS.anc2_zero o)
  unfold evW
  congr 1
  rw [show (X.anc2 o).map (fun b => wholeQ ((outerN (hS.k2 b)).2 (osec o))) =
    ((X.anc2 o).map hS.k2).map (fun b => wholeQ ((outerN b).2 (osec o))) by rw [List.map_map]; rfl]
  exact progWQ_perm 7 _ (hp.map _) 1

/-- **`U` of the one-program form is the same explicit rational `Uq`** (relaxed hypotheses). -/
theorem steane_U_eqR (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypR w tA phA sA tB oc sB) :
    X.U w = ((Uq : ℚ) : ℝ) := by
  unfold TwoLevelC.U
  rw [Finset.sum_congr rfl fun b _ => pi2_eqR hS hT b,
    del_sum4 X.del2 (fun b => (hS.k2 b, sB b)) (fun k => ((outerN k.1).1 k.2 : ℝ))]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    hS.del_pX, hS.del_zX, hS.del_pZ, hS.del_zZ]
  rw [Fin.sum_univ_four, ev_eqR hS hT 0, ev_eqR hS hT 1, ev_eqR hS hT 2, ev_eqR hS hT 3]
  have e0 : osec 0 = false ∧ okind 0 = 0 := ⟨by decide, by decide⟩
  have e1 : osec 1 = true ∧ okind 1 = 0 := ⟨by decide, by decide⟩
  have e2 : osec 2 = false ∧ okind 2 = 1 := ⟨by decide, by decide⟩
  have e3 : osec 3 = true ∧ okind 3 = 1 := ⟨by decide, by decide⟩
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  unfold Uq Usec outerN
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

/-- **THE TWO-LEVEL STEANE BOUND under the relaxed hypotheses `TreeHypR`** (R3, R4, R5,
rejection in the attempt's old region), one program with sector-tagged readings. -/
theorem steane_two_level_R (hS : Skeleton1 X w tA sA tB sB)
    (hT : X.TreeHypR w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ 5299 / 10 ^ 16 := by
  have h := (TwoLevelC.closure_treesR hT).2 hP hLS
  rw [steane_U_eqR hS hT] at h
  have h2 : ((Uq : ℚ) : ℝ) ≤ ((5299 / 10 ^ 16 : ℚ) : ℝ) := Rat.cast_le.mpr Uq_le
  have h3 : ((5299 / 10 ^ 16 : ℚ) : ℝ) = 5299 / 10 ^ 16 := by push_cast; ring
  rw [h3] at h2
  exact h.trans h2

end MainR

end Steane

#print axioms Steane.steane_U_eqR
#print axioms Steane.steane_two_level_R

end FTQC
