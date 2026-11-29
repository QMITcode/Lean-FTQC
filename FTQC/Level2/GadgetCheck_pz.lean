/-
# Level 2: the gadget checks of type `pz`, decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_pz_silent : silentOK LT_pz = true := by decide +kernel
theorem LT_pz_zero : zeroOK LT_pz = true := by decide +kernel
theorem LT_pz_single_0 : singleOK_t LT_pz 0 = true := by decide +kernel
theorem LT_pz_single_1 : singleOK_t LT_pz 1 = true := by decide +kernel
theorem LT_pz_single_2 : singleOK_t LT_pz 2 = true := by decide +kernel
theorem LT_pz_single_3 : singleOK_t LT_pz 3 = true := by decide +kernel
theorem LT_pz_single_4 : singleOK_t LT_pz 4 = true := by decide +kernel
theorem LT_pz_single_5 : singleOK_t LT_pz 5 = true := by decide +kernel
theorem LT_pz_single_6 : singleOK_t LT_pz 6 = true := by decide +kernel
theorem LT_pz_single_7 : singleOK_t LT_pz 7 = true := by decide +kernel
theorem LT_pz_single_8 : singleOK_t LT_pz 8 = true := by decide +kernel
theorem LT_pz_single_9 : singleOK_t LT_pz 9 = true := by decide +kernel
theorem LT_pz_single_10 : singleOK_t LT_pz 10 = true := by decide +kernel
theorem LT_pz_single_11 : singleOK_t LT_pz 11 = true := by decide +kernel
theorem LT_pz_single_12 : singleOK_t LT_pz 12 = true := by decide +kernel
theorem LT_pz_single_13 : singleOK_t LT_pz 13 = true := by decide +kernel
theorem LT_pz_single_14 : singleOK_t LT_pz 14 = true := by decide +kernel
theorem LT_pz_single_15 : singleOK_t LT_pz 15 = true := by decide +kernel

end L2

end Q

end FTQC
