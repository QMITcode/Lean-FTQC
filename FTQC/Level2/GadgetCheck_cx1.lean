/-
# Level 2: the gadget checks of type `cx` (ticks 4..7), decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single_4 : singleOK_t LT_cx 4 = true := by decide +kernel
theorem LT_cx_single_5 : singleOK_t LT_cx 5 = true := by decide +kernel
theorem LT_cx_single_6 : singleOK_t LT_cx 6 = true := by decide +kernel
theorem LT_cx_single_7 : singleOK_t LT_cx 7 = true := by decide +kernel

end L2

end Q

end FTQC
