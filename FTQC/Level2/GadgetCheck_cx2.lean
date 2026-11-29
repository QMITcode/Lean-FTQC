/-
# Level 2: the gadget checks of type `cx` (ticks 8..11), decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single_8 : singleOK_t LT_cx 8 = true := by decide +kernel
theorem LT_cx_single_9 : singleOK_t LT_cx 9 = true := by decide +kernel
theorem LT_cx_single_10 : singleOK_t LT_cx 10 = true := by decide +kernel
theorem LT_cx_single_11 : singleOK_t LT_cx 11 = true := by decide +kernel

end L2

end Q

end FTQC
