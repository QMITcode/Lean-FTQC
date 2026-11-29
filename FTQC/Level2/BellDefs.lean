/-
# Level 2: the detector rows of the level-2 Bell-pair check, and the passes as constants
-/
import FTQC.Level2.BellConc
import FTQC.Level2.Dets2

set_option maxRecDepth 200000

namespace FTQC

namespace Q

namespace L2

/-- the level-2 detector rows -/
def R2 : List (List ℕ) := rows2 Bell1.circ Bell1.rows

theorem R2_length : R2.length = 14016 := by decide +kernel

theorem C2_cx : CXOk C2 := cxok_of_ticks C2 (by decide +kernel)

theorem R2_lt : (R2.all fun r => r.all fun q => decide (q < 2 ^ dep)) = true := by decide +kernel

/-- the transposed rows, the certificates and the forward pass, as constants -/
def T2 : BT := buildT R2
def F2 : TF := certsT C2 R2
def B2 : TF := fwdT C2 R2

end L2

end Q

end FTQC
