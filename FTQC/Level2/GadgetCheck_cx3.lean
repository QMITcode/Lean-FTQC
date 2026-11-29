/-
# Level 2: the gadget checks of type `cx` (ticks 12..15), decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single_12 : singleOK_t LT_cx 12 = true := by decide +kernel
theorem LT_cx_single_13 : singleOK_t LT_cx 13 = true := by decide +kernel
theorem LT_cx_single_14 : singleOK_t LT_cx 14 = true := by decide +kernel
theorem LT_cx_single_15 : singleOK_t LT_cx 15 = true := by decide +kernel

end L2

end Q

end FTQC
