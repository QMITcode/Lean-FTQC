/-
# Level one: the kernel checks of the Bell-pair check (see `Bell1.lean`)
-/
import FTQC.Quantum.Bell1Data

namespace FTQC

namespace Q

namespace Bell1

theorem locs_eq : circ.locs = locsLit := by decide +kernel

theorem nLocs_eq : circ.locs.length = 826 := by rw [locs_eq]; decide +kernel

theorem valid : circ.Valid := by unfold Circuit.Valid; decide +kernel

theorem cxok : CXOk circ := cxOK_sound circ (by rw [locs_eq]; decide +kernel)

theorem dets : detsOK circ.locs rows certs = true := by rw [locs_eq]; decide +kernel

theorem single_ok : (chkF 77 rows (runDec steps outs) 0 circ.locs).1 = true := by
  rw [locs_eq]; decide +kernel

theorem dec_zero : runDec steps outs 0 = 0 := by decide +kernel

end Bell1

end Q

end FTQC
