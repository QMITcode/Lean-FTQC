/-
Stage 8b: the two-level Steane skeleton as ONE program with SECTOR-TAGGED READINGS, through the
one-program theorem `TwoLevelC.closure_treesCG` (= `Main.two_level_closure`).

An element of `Q1` is a reading: a physical inner ancilla together with the sector `sA q` in
which an event reads it; likewise `Q2` with `sB`. `Ω = Fin 4` holds the four outer events of
both sectors, as `OUTER` of `steane_inst.py`: 0 = X ec2, 1 = Z ec2, 2 = X out, 3 = Z out.
Then `v(e)` reads every consumed inner ancilla in its own sector, exactly as `steane_inst.py`
weighs each event in the sector of its atoms, and `U` is the same total `Uq` as in
`SteaneInstance.lean` (whose `Uq_val`, `Uq_le` are reused). Nothing earlier is modified.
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

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace Steane

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns CardForms

/-- sector of outer event `o` (0 X ec2, 1 Z ec2, 2 X out, 3 Z out) -/
def osec (o : Fin 4) : Bool := decide (o.val % 2 = 1)
/-- which outer event of its sector: `0` = ec2, `1` = out -/
def okind (o : Fin 4) : Fin 2 := if o.val < 2 then 0 else 1

section Skel1

variable {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]

/-- The combinatorial skeleton of the example as one program with sector-tagged readings. -/
structure Skeleton1 (X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)) (w : S → ℝ)
    (tA : Q1 → NTree (Fin 7)) (sA : Q1 → Bool) (tB : Q2 → TTreeG (Fin 7)) (sB : Q2 → Bool) where
  /-- kind of the physical inner ancilla of a reading: `true` = |+>, `false` = |0> -/
  k1 : Q1 → Bool
  /-- kind of the physical outer ancilla of a reading: `true` = |+>_L, `false` = |0>_L -/
  k2 : Q2 → Bool
  /-- enumeration of the inner events of column `c` of outer event `o` -/
  ev : (o : Fin 4) → Fin 7 → (Fin (colEv (osec o) (okind o)).length ↪ ι)
  w_eq : ∀ x, w x = 1 / 10 ^ 6
  tA_eq : ∀ q, tA q = if k1 q then plusT else zeroT
  tB_eq : ∀ q, tB q = if k2 q then plus2T else zero2T
  t1_eq : X.t1 = 1
  t2_eq : X.t2 = 1
  inner_eq : ∀ o c, X.inner2 o c = univ.map (ev o c)
  /-- locations of the `j`-th event of column `c` of outer event `o` -/
  ev_loc : ∀ o c j i, (X.Loc1 (ev o c j) i).card = ((colEv (osec o) (okind o)).get j).1
  /-- its consumed readings are all of the sector of `o` ... -/
  ev_sec : ∀ o c j, ∀ a ∈ X.anc1 (ev o c j), sA a = osec o
  /-- ... with the prescribed numbers of |+> and |0> -/
  ev_plus : ∀ o c j, ((X.anc1 (ev o c j)).map k1).count true =
    ((colEv (osec o) (okind o)).get j).2.1
  ev_zero : ∀ o c j, ((X.anc1 (ev o c j)).map k1).count false =
    ((colEv (osec o) (okind o)).get j).2.2
  /-- consumed outer readings of outer event `o`: all of its sector, prescribed counts -/
  anc2_sec : ∀ o, ∀ b ∈ X.anc2 o, sB b = osec o
  anc2_plus : ∀ o, ((X.anc2 o).map k2).count true = (anc2K (osec o) (okind o)).1
  anc2_zero : ∀ o, ((X.anc2 o).map k2).count false = (anc2K (osec o) (okind o)).2
  /-- delivered readings: (kind, sector) = (|+>_L, X) once, (|0>_L, X) twice, (|+>_L, Z) once,
  (|0>_L, Z) twice -/
  del_pX : (X.del2.filter (fun b => (k2 b, sB b) = (true, false))).card = 1
  del_zX : (X.del2.filter (fun b => (k2 b, sB b) = (false, false))).card = 2
  del_pZ : (X.del2.filter (fun b => (k2 b, sB b) = (true, true))).card = 1
  del_zZ : (X.del2.filter (fun b => (k2 b, sB b) = (false, true))).card = 2

end Skel1

lemma del_sum4 {Q2 : Type*} [DecidableEq Q2] (D : Finset Q2) (key : Q2 → Bool × Bool)
    (g : Bool × Bool → ℝ) :
    ∑ b ∈ D, g (key b) = ∑ k : Bool × Bool, ((D.filter (fun b => key b = k)).card : ℝ) * g k := by
  rw [← Finset.sum_fiberwise D key (fun b => g (key b))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2], sum_const, nsmul_eq_mul]

section Main1

variable {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]
  {X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)} {w : S → ℝ}
  {tA : Q1 → NTree (Fin 7)} {sA : Q1 → Bool} {phA : Q1 → Phys S (Fin 7)}
  {tB : Q2 → TTreeG (Fin 7)} {sB : Q2 → Bool} {oc : Q2 → OCone S ι (Fin 7)}

lemma pi1_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) (a : Q1) :
    X.pi1 a = ((innerN (hS.k1 a)).1 (sA a) : ℝ) := by
  rw [hT.epi1 a, hS.tA_eq a]
  cases hS.k1 a
  · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_pi, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plusT_eq, numsN_pi, Fintype.card_fin]; rfl

lemma mu1_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) (a : Q1) :
    IsCard (X.mu1 a) ((innerN (hS.k1 a)).2 (sA a)) := by
  intro A
  rw [hT.emu1 a, hS.tA_eq a]
  cases hS.k1 a
  · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_mu, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plusT_eq, numsN_mu, Fintype.card_fin]; rfl

/-- the weight of the `j`-th event of column `c` of outer event `o`: its readings are all of
the sector of `o`, so it is `vbar` of its shape in that sector -/
lemma v_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) (j : Fin (colEv (osec o) (okind o)).length) :
    X.v w (hS.ev o c j) = (vS ((colEv (osec o) (okind o)).get j) (osec o) : ℝ) := by
  unfold TwoLevelC.v
  rw [hS.t1_eq]
  have hw : ∀ x, w x = ((pQ : ℚ) : ℝ) := fun x => by rw [hS.w_eq x, ← p_eq]; rfl
  rw [coneW_eq hw (hS.ev_loc o c j) (hT.E_nodup _) (fun a => (innerN (hS.k1 a)).1 (osec o))
    (fun a => (innerN (hS.k1 a)).2 (osec o))
    (fun a ha => by rw [pi1_eq1 hS hT a, hS.ev_sec o c j a ha])
    (fun a ha => by have h := mu1_eq1 hS hT a; rw [hS.ev_sec o c j a ha] at h; exact h) 1,
    Fintype.card_fin]
  have hp := perm_kinds (hS.ev_plus o c j) (hS.ev_zero o c j)
  unfold vS vbar
  congr 1
  rw [show (X.anc1 (hS.ev o c j)).map (fun a => (innerN (hS.k1 a)).1 (osec o)) =
      ((X.anc1 (hS.ev o c j)).map hS.k1).map (fun b => (innerN b).1 (osec o)) by rw [List.map_map]; rfl,
    show (X.anc1 (hS.ev o c j)).map (fun a => (innerN (hS.k1 a)).2 (osec o)) =
      ((X.anc1 (hS.ev o c j)).map hS.k1).map (fun b => (innerN b).2 (osec o)) by rw [List.map_map]; rfl]
  exact coneWQ_perm 7 _ pQ (hp.map _) (hp.map _) 1

lemma col_sum1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB)
    (o : Fin 4) (c : Fin 7) :
    ∑ e ∈ X.inner2 o c, X.v w e = (betaQ (osec o) (okind o) : ℝ) := by
  rw [hS.inner_eq o c, Finset.sum_map]
  rw [Finset.sum_congr rfl fun j _ => v_eq1 hS hT o c j]
  rw [sum_fin_get (colEv (osec o) (okind o)) (fun e => (vS e (osec o) : ℝ))]
  unfold betaQ
  push_cast
  rw [List.map_map]
  rfl

lemma pi2_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) (b : Q2) :
    X.pi2 b = ((outerN (hS.k2 b)).1 (sB b) : ℝ) := by
  rw [hT.epi2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2T_eq, numsTG_pi, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2T_eq, numsTG_pi, Fintype.card_fin]; rfl

lemma mu2_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) (b : Q2) :
    IsCard (X.mu2 b) (wholeQ ((outerN (hS.k2 b)).2 (sB b))) := by
  intro A
  rw [hT.emu2 b, hS.tB_eq b]
  cases hS.k2 b
  · rw [if_neg Bool.false_ne_true, zero2T_eq, wholeMu_numsTG, Fintype.card_fin]; rfl
  · rw [if_pos rfl, plus2T_eq, wholeMu_numsTG, Fintype.card_fin]; rfl

lemma ev_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) (o : Fin 4) :
    progW (X.v w) (X.inner2 o) (X.anc2 o) X.mu2 X.t2 = (evW (osec o) (okind o) : ℝ) := by
  rw [hS.t2_eq, progW_eq (col_sum1 hS hT o) (fun b => wholeQ ((outerN (hS.k2 b)).2 (osec o)))
    (fun b hb => by have h := mu2_eq1 hS hT b; rw [hS.anc2_sec o b hb] at h; exact h) 1,
    Fintype.card_fin]
  have hp := perm_kinds (hS.anc2_plus o) (hS.anc2_zero o)
  unfold evW
  congr 1
  rw [show (X.anc2 o).map (fun b => wholeQ ((outerN (hS.k2 b)).2 (osec o))) =
    ((X.anc2 o).map hS.k2).map (fun b => wholeQ ((outerN b).2 (osec o))) by rw [List.map_map]; rfl]
  exact progWQ_perm 7 _ (hp.map _) 1

/-- **`U` of the one-program form is the same explicit rational `Uq`.** -/
theorem steane_U_eq1 (hS : Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB) :
    X.U w = ((Uq : ℚ) : ℝ) := by
  unfold TwoLevelC.U
  rw [Finset.sum_congr rfl fun b _ => pi2_eq1 hS hT b,
    del_sum4 X.del2 (fun b => (hS.k2 b, sB b)) (fun k => ((outerN k.1).1 k.2 : ℝ))]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    hS.del_pX, hS.del_zX, hS.del_pZ, hS.del_zZ]
  rw [Fin.sum_univ_four, ev_eq1 hS hT 0, ev_eq1 hS hT 1, ev_eq1 hS hT 2, ev_eq1 hS hT 3]
  have e0 : osec 0 = false ∧ okind 0 = 0 := ⟨by decide, by decide⟩
  have e1 : osec 1 = true ∧ okind 1 = 0 := ⟨by decide, by decide⟩
  have e2 : osec 2 = false ∧ okind 2 = 1 := ⟨by decide, by decide⟩
  have e3 : osec 3 = true ∧ okind 3 = 1 := ⟨by decide, by decide⟩
  rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  unfold Uq Usec outerN
  simp only [if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

/-- **THE TWO-LEVEL STEANE BOUND, one program with sector-tagged readings.** -/
theorem steane_two_level_one (hS : Skeleton1 X w tA sA tB sB)
    (hT : X.TreeHypG w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ 5299 / 10 ^ 16 := by
  have h := (TwoLevelC.closure_treesCG hT).2 hP hLS
  rw [steane_U_eq1 hS hT] at h
  have h2 : ((Uq : ℚ) : ℝ) ≤ ((5299 / 10 ^ 16 : ℚ) : ℝ) := Rat.cast_le.mpr Uq_le
  have h3 : ((5299 / 10 ^ 16 : ℚ) : ℝ) = 5299 / 10 ^ 16 := by push_cast; ring
  rw [h3] at h2
  exact h.trans h2

end Main1

end Steane

#print axioms Steane.steane_U_eq1
#print axioms Steane.steane_two_level_one

end FTQC
