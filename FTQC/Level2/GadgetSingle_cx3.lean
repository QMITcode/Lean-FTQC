/-
# Level 2: single-fault checks of type `cx` (kernel)
-/
import FTQC.Level2.GadgetSingle

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single2_12 : singleOK2_t LT_cx 12 = true := by decide +kernel
theorem LT_cx_single2_13 : singleOK2_t LT_cx 13 = true := by decide +kernel
theorem LT_cx_single2_14 : singleOK2_t LT_cx 14 = true := by decide +kernel
theorem LT_cx_single2_15 : singleOK2_t LT_cx 15 = true := by decide +kernel

end L2

end Q

end FTQC
