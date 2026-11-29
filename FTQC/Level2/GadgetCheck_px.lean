/-
# Level 2: the gadget checks of type `px`, decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_px_silent : silentOK LT_px = true := by decide +kernel
theorem LT_px_zero : zeroOK LT_px = true := by decide +kernel
theorem LT_px_single_0 : singleOK_t LT_px 0 = true := by decide +kernel
theorem LT_px_single_1 : singleOK_t LT_px 1 = true := by decide +kernel
theorem LT_px_single_2 : singleOK_t LT_px 2 = true := by decide +kernel
theorem LT_px_single_3 : singleOK_t LT_px 3 = true := by decide +kernel
theorem LT_px_single_4 : singleOK_t LT_px 4 = true := by decide +kernel
theorem LT_px_single_5 : singleOK_t LT_px 5 = true := by decide +kernel
theorem LT_px_single_6 : singleOK_t LT_px 6 = true := by decide +kernel
theorem LT_px_single_7 : singleOK_t LT_px 7 = true := by decide +kernel
theorem LT_px_single_8 : singleOK_t LT_px 8 = true := by decide +kernel
theorem LT_px_single_9 : singleOK_t LT_px 9 = true := by decide +kernel
theorem LT_px_single_10 : singleOK_t LT_px 10 = true := by decide +kernel
theorem LT_px_single_11 : singleOK_t LT_px 11 = true := by decide +kernel
theorem LT_px_single_12 : singleOK_t LT_px 12 = true := by decide +kernel
theorem LT_px_single_13 : singleOK_t LT_px 13 = true := by decide +kernel
theorem LT_px_single_14 : singleOK_t LT_px 14 = true := by decide +kernel
theorem LT_px_single_15 : singleOK_t LT_px 15 = true := by decide +kernel

end L2

end Q

end FTQC
