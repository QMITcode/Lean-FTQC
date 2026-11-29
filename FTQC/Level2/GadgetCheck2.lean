/-
# Level 2: the input codewords are codewords on every block (kernel)
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

/-- the input codewords are codewords on every block of the type -/
def inCodesOK (L : LType) : Bool :=
  (inCodes L).all fun w => L.blk.all fun o => isCode (w.1 / 2 ^ o) && isCode (w.2 / 2 ^ o)

theorem LT_pz_inCodes : inCodesOK LT_pz = true := by decide +kernel
theorem LT_px_inCodes : inCodesOK LT_px = true := by decide +kernel
theorem LT_cx_inCodes : inCodesOK LT_cx = true := by decide +kernel
theorem LT_id_inCodes : inCodesOK LT_id = true := by decide +kernel
theorem LT_mz_inCodes : inCodesOK LT_mz = true := by decide +kernel
theorem LT_mx_inCodes : inCodesOK LT_mx = true := by decide +kernel

end L2

end Q

end FTQC
