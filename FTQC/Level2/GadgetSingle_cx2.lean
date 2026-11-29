/-
# Level 2: single-fault checks of type `cx` (kernel)
-/
import FTQC.Level2.GadgetSingle

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single2_8 : singleOK2_t LT_cx 8 = true := by decide +kernel
theorem LT_cx_single2_9 : singleOK2_t LT_cx 9 = true := by decide +kernel
theorem LT_cx_single2_10 : singleOK2_t LT_cx 10 = true := by decide +kernel
theorem LT_cx_single2_11 : singleOK2_t LT_cx 11 = true := by decide +kernel

end L2

end Q

end FTQC
