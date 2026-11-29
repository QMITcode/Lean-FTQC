/-
Stage 11A, part 3: the outer check step in the stage-9 machine: the logical values of the
frames after the step (via T2) and the honest decoded bits of the partner's measurement (via
`lbit_seen`).

For the step model of sector `x` with inputs `A` (survivor) and `B` (partner) whose frames are
`frA`, `frB`, writing `Λ_A c s = L(frA c s)`, `Λ_B c s = L(frB c s)`:
* decoded bit of the partner's column `c`: `Λ_A c x + Λ_B c x + L(ftm of the measurement at c)`;
* survivor, checked sector `x`: `Λ_A c x + L(ftm of its correction of sector x at c)`;
* survivor, other sector `s ≠ x`: `Λ_A c s + Λ_B c s + L(ftm of its correction of sector s)`.
The other-sector terms of the survivor's two corrections vanish because the ancillas are
stabilizer-type there (|+> in Z, |0> in X; junk readings have frame `0`).
-/
import Mathlib
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerGood
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf
import FTQC.Factory.FactoryOuterModel

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)
variable {x : Bool} {p : TPos} {a : ℕ} {sA sB : Stat S} {inA frA inB frB : Hon S} {F : Finset S}

section
variable (x p a sA sB inA frA inB frB)

lemma s_prog0 : (X.stepM x p a sA sB inA inB).prog[0]? = some (.new2 false) := rfl
lemma s_prog1 : (X.stepM x p a sA sB inA inB).prog[1]? = some (.new2 true) := rfl
lemma s_prog2 : (X.stepM x p a sA sB inA inB).prog[2]? = some (cxOf x) := rfl
lemma s_prog3 : (X.stepM x p a sA sB inA inB).prog[3]? = some (.meas x true) := rfl
lemma s_prog4 : (X.stepM x p a sA sB inA inB).prog[4]? = some (.ec false false) := rfl
lemma s_prog5 : (X.stepM x p a sA sB inA inB).prog[5]? = some (.ec true false) := rfl

lemma s_oC0 (F : Finset S) (s : Bool) (c : Fin 7) :
    (X.stepM x p a sA sB inA inB).oC (X.stepQ inA frA inB frB) F (0, s) c = frA F c s := by
  simp [Model.oC, stepM, stepQ, pi_add_self_left]

lemma s_oC1 (F : Finset S) (s : Bool) (c : Fin 7) :
    (X.stepM x p a sA sB inA inB).oC (X.stepQ inA frA inB frB) F (1, s) c = frB F c s := by
  simp [Model.oC, stepM, stepQ, pi_add_self_left]

end

local notation "MM" => X.stepM x p a sA sB inA inB
local notation "QQ" => X.stepQ inA frA inB frB

lemma s_fr0 (b : Bool) (s : Bool) (c : Fin 7) : (MM).frL QQ F 0 b s c = 0 := by
  simp [Model.frL, Model.split]

lemma s_fr2 (b : Bool) (s : Bool) (c : Fin 7) :
    (MM).frL QQ F 2 b s c = if b then Steane.par (frB F c s) else Steane.par (frA F c s) := by
  rw [(MM).T2 QQ F 1 _ (X.s_prog1 x p a sA sB inA inB)]
  simp only [Model.lstep]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [(MM).T2 QQ F 0 _ (X.s_prog0 x p a sA sB inA inB)]
    simp only [Model.lstep, if_true]
    show Steane.par ((MM).oC QQ F (0, s) c) = _
    rw [X.s_oC0]
  · simp only [if_true]
    show Steane.par ((MM).oC QQ F (1, s) c) = _
    rw [X.s_oC1]

/-- the partner after the transversal CX, checked sector -/
lemma s_fr3B (c : Fin 7) :
    (MM).frL QQ F 3 true x c = Steane.par (frA F c x) + Steane.par (frB F c x) := by
  rw [(MM).T2 QQ F 2 _ (X.s_prog2 x p a sA sB inA inB)]
  cases x <;> simp [cxOf, Model.lstep, X.s_fr2] <;> ring

/-- the survivor after the transversal CX, checked sector -/
lemma s_fr3A (c : Fin 7) : (MM).frL QQ F 3 false x c = Steane.par (frA F c x) := by
  rw [(MM).T2 QQ F 2 _ (X.s_prog2 x p a sA sB inA inB)]
  cases x <;> simp [cxOf, Model.lstep, X.s_fr2]

/-- the survivor after the transversal CX, other sector -/
lemma s_fr3O (c : Fin 7) :
    (MM).frL QQ F 3 false (!x) c = Steane.par (frA F c (!x)) + Steane.par (frB F c (!x)) := by
  rw [(MM).T2 QQ F 2 _ (X.s_prog2 x p a sA sB inA inB)]
  cases x <;> simp [cxOf, Model.lstep, X.s_fr2]

/-- the survivor's two corrections: each adds its failure term in its own sector, nothing in
the other -/
lemma s_fr6 (s : Bool) (c : Fin 7) :
    (MM).frL QQ F 6 false s c = (MM).frL QQ F 3 false s c +
      Steane.par ((MM).ftmAt QQ F (fe s) c) := by
  rw [(MM).T2 QQ F 5 _ (X.s_prog5 x p a sA sB inA inB),
    (MM).T2 QQ F 4 _ (X.s_prog4 x p a sA sB inA inB),
    (MM).T2 QQ F 3 _ (X.s_prog3 x p a sA sB inA inB)]
  have h4 := ftmAt_eq (MM) QQ (F := F) (X.s_prog4 x p a sA sB inA inB) rfl c
  have h5 := ftmAt_eq (MM) QQ (F := F) (X.s_prog5 x p a sA sB inA inB) rfl c
  have z4 : Steane.par (inp1f X.kA X.embA X.adv (ORd.step p a 4 c, true) F +
      X.d1z (ORd.step p a 4 c, true) F) = 0 := X.L_aCz _ F rfl
  have z5 : Steane.par (inp1f X.kA X.embA X.adv (ORd.step p a 5 c, false) F +
      X.d1z (ORd.step p a 5 c, false) F) = 0 := X.L_aCz _ F rfl
  cases s
  · simp only [Model.lstep, if_true, Bool.false_eq_true, if_false, fe]
    rw [h4]
    show (MM).frL QQ F 3 false false c + Steane.par _ + Steane.par
      (inp1f X.kA X.embA X.adv (ORd.step p a 5 c, false) F + X.d1z (ORd.step p a 5 c, false) F) = _
    rw [z5, add_zero]
  · simp only [Model.lstep, if_true, Bool.false_eq_true, if_false, fe]
    rw [h5]
    show (MM).frL QQ F 3 false true c + Steane.par
      (inp1f X.kA X.embA X.adv (ORd.step p a 4 c, true) F + X.d1z (ORd.step p a 4 c, true) F) +
      Steane.par _ = _
    rw [z4, add_zero]

/-- **The survivor's output, checked sector.** -/
theorem s_out_x (c : Fin 7) :
    (MM).frL QQ F 6 false x c = Steane.par (frA F c x) + Steane.par ((MM).ftmAt QQ F (fe x) c) := by
  rw [X.s_fr6, X.s_fr3A]

/-- **The survivor's output, other sector.** -/
theorem s_out_o (c : Fin 7) :
    (MM).frL QQ F 6 false (!x) c = Steane.par (frA F c (!x)) + Steane.par (frB F c (!x)) +
      Steane.par ((MM).ftmAt QQ F (fe (!x)) c) := by
  rw [X.s_fr6, X.s_fr3O]

/-- **The honest decoded bits of the partner's measurement** (the outer syndrome pattern that
the acceptance rule tests). -/
theorem s_ye (c : Fin 7) :
    (MM).ye F 3 c = Steane.par (frA F c x) + Steane.par (frB F c x) +
      Steane.par ((MM).ftmAt QQ F 3 c) := by
  have h := (MM).lbit_seen QQ F 3 (.meas x true) c
  have hf := ftmAt_eq (MM) QQ (F := F) (X.s_prog3 x p a sA sB inA inB) rfl c
  have hy : (MM).ye F 3 c =
      ((MM).code (Op.meas x true).sec).lbit ((MM).seen F 3 ((MM).run F 3) (.meas x true) c) := by
    simp only [Model.ye, X.s_prog3]; rfl
  rw [hy, h, ← hf]
  show Steane.par (((MM).split QQ F 3).fr true x c) + Steane.par ((MM).ftmAt QQ F 3 c) = _
  rw [show Steane.par (((MM).split QQ F 3).fr true x c) = (MM).frL QQ F 3 true x c from rfl,
    X.s_fr3B]

end OCtx

end FactoryOuter

#print axioms FactoryOuter.OCtx.s_out_x
#print axioms FactoryOuter.OCtx.s_out_o
#print axioms FactoryOuter.OCtx.s_ye

end FTQC
