/-
# Level 2: the gadget checks of type `mz`, decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_mz_silent : silentOK LT_mz = true := by decide +kernel
theorem LT_mz_zero : zeroOK LT_mz = true := by decide +kernel
theorem LT_mz_resid_0 : residOK_o LT_mz 0 = true := by decide +kernel
theorem LT_mz_single_0 : singleOK_t LT_mz 0 = true := by decide +kernel
theorem LT_mz_single_1 : singleOK_t LT_mz 1 = true := by decide +kernel
theorem LT_mz_single_2 : singleOK_t LT_mz 2 = true := by decide +kernel
theorem LT_mz_single_3 : singleOK_t LT_mz 3 = true := by decide +kernel
theorem LT_mz_single_4 : singleOK_t LT_mz 4 = true := by decide +kernel
theorem LT_mz_single_5 : singleOK_t LT_mz 5 = true := by decide +kernel
theorem LT_mz_single_6 : singleOK_t LT_mz 6 = true := by decide +kernel
theorem LT_mz_single_7 : singleOK_t LT_mz 7 = true := by decide +kernel
theorem LT_mz_single_8 : singleOK_t LT_mz 8 = true := by decide +kernel
theorem LT_mz_single_9 : singleOK_t LT_mz 9 = true := by decide +kernel
theorem LT_mz_single_10 : singleOK_t LT_mz 10 = true := by decide +kernel
theorem LT_mz_single_11 : singleOK_t LT_mz 11 = true := by decide +kernel
theorem LT_mz_single_12 : singleOK_t LT_mz 12 = true := by decide +kernel
theorem LT_mz_single_13 : singleOK_t LT_mz 13 = true := by decide +kernel
theorem LT_mz_single_14 : singleOK_t LT_mz 14 = true := by decide +kernel
theorem LT_mz_single_15 : singleOK_t LT_mz 15 = true := by decide +kernel

end L2

end Q

end FTQC
