/-
Stage 5, T5 (evaluation): the closed-form program `triQ` is computable; `#eval` on rationals.
A depth-2 tree over `C = Fin 2` (two coordinates), `w_min = 2`, three attempts per node (K = 3), every
leaf triple `(π, L, ℓ) = (1/1000, [(1, 1/1000)], 1/1000)`, step rates `q_m = q_g = 1/1000`,
`ρ_step = 0`; the root checks sector `false`, the two depth-1 nodes check sector `true`.
-/
import Mathlib
import FTQC.Cover.ModesTree

namespace FTQC

open ModesT

def leafT : Bool → Tri := fun _ => ((1 : ℚ) / 1000, [((1 : ℚ), (1 : ℚ) / 1000)], (1 : ℚ) / 1000)
def npT : QParams := ⟨3, 2, 1 / 1000, fun _ => 1 / 1000, 0⟩
def t1Q : QTree (Fin 2) := .node true npT (.leaf leafT) (.leaf leafT)
def tQ : QTree (Fin 2) := .node false npT t1Q t1Q

-- depth 1, checked sector `true`: junk weight, latest rate, whole-dirt moment at |A| = 1, 2
#eval (triQ t1Q true).1
#eval (triQ t1Q true).2.2
#eval momQ (shift (triQ t1Q true).2.1 (triQ t1Q true).2.2) 1
#eval momQ (shift (triQ t1Q true).2.1 (triQ t1Q true).2.2) 2
-- root, checked sector `false`
#eval (triQ tQ false).1
#eval momQ (shift (triQ tQ false).2.1 (triQ tQ false).2.2) 1
#eval momQ (shift (triQ tQ false).2.1 (triQ tQ false).2.2) 2
-- root, other sector `true`
#eval (triQ tQ true).1
#eval momQ (shift (triQ tQ true).2.1 (triQ tQ true).2.2) 1
-- the closed-form admissibility `ρ_Q < 1` at the three nodes, decided on rationals
#eval decide (rhoQ 2 0 ((triQ (C := Fin 2) (.leaf leafT)) true)
  ((triQ (C := Fin 2) (.leaf leafT)) true) < 1)
#eval decide (rhoQ 2 0 (triQ t1Q false) (triQ t1Q false) < 1)
#eval rhoQ 2 0 (triQ t1Q false) (triQ t1Q false)

end FTQC
