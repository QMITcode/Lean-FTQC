/-
# Level 2: the gadget checks of type `mx`, decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_mx_silent : silentOK LT_mx = true := by decide +kernel
theorem LT_mx_zero : zeroOK LT_mx = true := by decide +kernel
theorem LT_mx_resid_0 : residOK_o LT_mx 0 = true := by decide +kernel
theorem LT_mx_single_0 : singleOK_t LT_mx 0 = true := by decide +kernel
theorem LT_mx_single_1 : singleOK_t LT_mx 1 = true := by decide +kernel
theorem LT_mx_single_2 : singleOK_t LT_mx 2 = true := by decide +kernel
theorem LT_mx_single_3 : singleOK_t LT_mx 3 = true := by decide +kernel
theorem LT_mx_single_4 : singleOK_t LT_mx 4 = true := by decide +kernel
theorem LT_mx_single_5 : singleOK_t LT_mx 5 = true := by decide +kernel
theorem LT_mx_single_6 : singleOK_t LT_mx 6 = true := by decide +kernel
theorem LT_mx_single_7 : singleOK_t LT_mx 7 = true := by decide +kernel
theorem LT_mx_single_8 : singleOK_t LT_mx 8 = true := by decide +kernel
theorem LT_mx_single_9 : singleOK_t LT_mx 9 = true := by decide +kernel
theorem LT_mx_single_10 : singleOK_t LT_mx 10 = true := by decide +kernel
theorem LT_mx_single_11 : singleOK_t LT_mx 11 = true := by decide +kernel
theorem LT_mx_single_12 : singleOK_t LT_mx 12 = true := by decide +kernel
theorem LT_mx_single_13 : singleOK_t LT_mx 13 = true := by decide +kernel
theorem LT_mx_single_14 : singleOK_t LT_mx 14 = true := by decide +kernel
theorem LT_mx_single_15 : singleOK_t LT_mx 15 = true := by decide +kernel

end L2

end Q

end FTQC
