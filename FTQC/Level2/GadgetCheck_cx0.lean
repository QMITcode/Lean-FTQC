/-
# Level 2: the gadget checks of type `cx` (ticks 0..3), decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_silent : silentOK LT_cx = true := by decide +kernel
theorem LT_cx_zero : zeroOK LT_cx = true := by decide +kernel
theorem LT_cx_resid_0 : residOK_o LT_cx 0 = true := by decide +kernel
theorem LT_cx_resid_7 : residOK_o LT_cx 7 = true := by decide +kernel
theorem LT_cx_single_0 : singleOK_t LT_cx 0 = true := by decide +kernel
theorem LT_cx_single_1 : singleOK_t LT_cx 1 = true := by decide +kernel
theorem LT_cx_single_2 : singleOK_t LT_cx 2 = true := by decide +kernel
theorem LT_cx_single_3 : singleOK_t LT_cx 3 = true := by decide +kernel

end L2

end Q

end FTQC
