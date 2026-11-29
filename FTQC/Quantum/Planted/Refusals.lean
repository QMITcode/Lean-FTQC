/-
# Planted defects refused by the kernel checks

* `hook_refused`: without the Goto hook-correction tables the single-fault pass rejects the
  Bell-pair check (a single fault in a preparation leaves a weight-two error).
* `det_refused`: a single-qubit X readout of block A, whose outcome is uniformly random, is not
  accepted as a detector.
-/
import FTQC.Quantum.Planted.HookData
import FTQC.Quantum.Planted.DetData

namespace FTQC.Q

theorem PlantedHook.hook_refused :
    (chkF 77 PlantedHook.rows (runDec PlantedHook.steps PlantedHook.outs) 0
      PlantedHook.locsLit).1 = false := by decide +kernel

theorem PlantedDet.det_refused :
    detsOK PlantedDet.locsLit PlantedDet.rows PlantedDet.certs = false := by decide +kernel

end FTQC.Q
