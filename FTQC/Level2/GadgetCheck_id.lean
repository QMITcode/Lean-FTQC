/-
# Level 2: the gadget checks of type `id`, decided by the kernel
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

theorem LT_id_silent : silentOK LT_id = true := by decide +kernel
theorem LT_id_zero : zeroOK LT_id = true := by decide +kernel
theorem LT_id_resid_0 : residOK_o LT_id 0 = true := by decide +kernel
theorem LT_id_single_0 : singleOK_t LT_id 0 = true := by decide +kernel
theorem LT_id_single_1 : singleOK_t LT_id 1 = true := by decide +kernel
theorem LT_id_single_2 : singleOK_t LT_id 2 = true := by decide +kernel
theorem LT_id_single_3 : singleOK_t LT_id 3 = true := by decide +kernel
theorem LT_id_single_4 : singleOK_t LT_id 4 = true := by decide +kernel
theorem LT_id_single_5 : singleOK_t LT_id 5 = true := by decide +kernel
theorem LT_id_single_6 : singleOK_t LT_id 6 = true := by decide +kernel
theorem LT_id_single_7 : singleOK_t LT_id 7 = true := by decide +kernel
theorem LT_id_single_8 : singleOK_t LT_id 8 = true := by decide +kernel
theorem LT_id_single_9 : singleOK_t LT_id 9 = true := by decide +kernel
theorem LT_id_single_10 : singleOK_t LT_id 10 = true := by decide +kernel
theorem LT_id_single_11 : singleOK_t LT_id 11 = true := by decide +kernel
theorem LT_id_single_12 : singleOK_t LT_id 12 = true := by decide +kernel
theorem LT_id_single_13 : singleOK_t LT_id 13 = true := by decide +kernel
theorem LT_id_single_14 : singleOK_t LT_id 14 = true := by decide +kernel
theorem LT_id_single_15 : singleOK_t LT_id 15 = true := by decide +kernel

end L2

end Q

end FTQC
