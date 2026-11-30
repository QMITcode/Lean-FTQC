/-
# Planted-defect controls and axiom integrity audit (`FTQC.HighRate`)

* **Plant P1 (`plant_P1_bad_detector_rejected`)**: corrupting one bit of an ideal
  detector parity mask on a Clifford + `prepT` gadget is rejected by `detsOKH`
  using kernel reduction (`decide +kernel`).
* **Axiom audit**: `#print axioms` verifies every Stage 1 headline theorem depends
  strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`,
  zero `Lean.ofReduceBool` / `native_decide`).
-/
import FTQC.HighRate.DistanceCert

namespace FTQC
namespace HR

/-- Small Clifford + `prepT` gadget preparing `(0, Z_0 Z_1)` stabilizer outcome on `cert = 2` (`Z_1`). -/
def p1Gadget : List (OpH 3) :=
  [.prepZ 0, .prepX 1, .prepT 2, .cx 1 0, .measX 1, .measX 0]

theorem p1Gadget_cx_ok : cxOKH p1Gadget = true := by decide +kernel

theorem p1Gadget_order_ok : prepTOrderOK p1Gadget = true := by decide +kernel

theorem p1Gadget_valid_detector : detsOKH p1Gadget [3] [2] = true := by decide +kernel

/-- **Plant P1 control:** Flipping bit 0 of the ideal detector mask (`3 ↦ 2`) fails `detsOKH`. -/
theorem plant_P1_bad_detector_rejected : detsOKH p1Gadget [2] [2] = false := by decide +kernel

#print axioms FTQC.HR.random_tv_le
#print axioms FTQC.HR.ft_of_distance_linear
#print axioms FTQC.HR.ft_of_circuit_distance
#print axioms FTQC.HR.ft_of_checksH_t1
#print axioms FTQC.HR.orbitRefCert_sound
#print axioms FTQC.HR.p1Gadget_valid_detector
#print axioms FTQC.HR.plant_P1_bad_detector_rejected

end HR
end FTQC
