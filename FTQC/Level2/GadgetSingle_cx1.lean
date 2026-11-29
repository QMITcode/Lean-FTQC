/-
# Level 2: single-fault checks of type `cx` (kernel)
-/
import FTQC.Level2.GadgetSingle

namespace FTQC

namespace Q

namespace L2

theorem LT_cx_single2_4 : singleOK2_t LT_cx 4 = true := by decide +kernel
theorem LT_cx_single2_5 : singleOK2_t LT_cx 5 = true := by decide +kernel
theorem LT_cx_single2_6 : singleOK2_t LT_cx 6 = true := by decide +kernel
theorem LT_cx_single2_7 : singleOK2_t LT_cx 7 = true := by decide +kernel

end L2

end Q

end FTQC
