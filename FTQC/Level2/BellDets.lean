/-
# Level 2: the detectors of the level-2 Bell-pair check (kernel)
-/
import FTQC.Level2.BellDefs

set_option maxRecDepth 200000

namespace FTQC

namespace Q

namespace L2

theorem C2_certsZ : ((List.range 21945).all fun q => (BT.get dep F2.t q).1 == 0) = true := by
  decide +kernel

theorem C2_back : ((List.range 21945).all fun q => BT.get dep B2.t q == BT.get dep T2 q) = true := by
  decide +kernel

theorem C2_sign : (B2.s == 0) = true := by decide +kernel

/-- **Every level-2 row is a detector of the ideal run.** -/
theorem C2_detector (j : ℕ) (hj : j < R2.length) {E : Type*} [Fintype E] (e0 : E → ℂ)
    (r : Pat (concN Bell1.circ)) (e : E) (hne : irun C2 (init e0) C2.locs.length r e ≠ 0) :
    dot (rowP R2[j]) r = 0 := by
  have h1 := List.all_eq_true.mp C2_certsZ
  have h2 := List.all_eq_true.mp C2_back
  have h3 : B2.s = 0 := beq_iff_eq.mp C2_sign
  have hr := List.all_eq_true.mp R2_lt
  have hN : concN Bell1.circ ≤ 2 ^ dep := by rw [concN_bell]; decide
  exact dets2_sound C2 C2_cx R2 hN
    (fun r hr' q hq => by have := List.all_eq_true.mp (hr r hr') q hq; exact of_decide_eq_true this)
    (fun q hq => beq_iff_eq.mp (h1 q (List.mem_range.mpr (by rw [concN_bell] at hq; exact hq))))
    (fun q hq => beq_iff_eq.mp (h2 q (List.mem_range.mpr (by rw [concN_bell] at hq; exact hq))))
    h3 j hj e0 r e hne

end L2

end Q

end FTQC
