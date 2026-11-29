/-
# Level 2: single-fault checks of type `cx` (kernel)
-/
import FTQC.Level2.GadgetSingle

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single2_0 : singleOK2_t LT_cx 0 = true := by decide +kernel
theorem LT_cx_single2_1 : singleOK2_t LT_cx 1 = true := by decide +kernel
theorem LT_cx_single2_2 : singleOK2_t LT_cx 2 = true := by decide +kernel
theorem LT_cx_single2_3 : singleOK2_t LT_cx 3 = true := by decide +kernel

end L2

end Q

end FTQC
