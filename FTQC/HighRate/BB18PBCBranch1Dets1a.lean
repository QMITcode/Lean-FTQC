import Mathlib
import FTQC.HighRate.BB18PBCBranch1Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC1_cxok : CXOkH bb18PBC1Circ :=
  packedCxOK_sound bb18PBC1Circ (by decide) (by rw [bb18PBC1_packed_eq]; decide +kernel)

theorem bb18PBC1_ord : prepTOrderOK bb18PBC1Circ.locs = true :=
  packedPrepTOrder_sound _ (by decide) (by rw [bb18PBC1_packed_eq]; decide +kernel)

theorem bb18PBC1_dets_c0 :
    detsOKH bb18PBC1Circ.locs (bb18PBC1SynRows.take 60) (bb18PBC1SynCerts.take 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC1_packed_eq]; decide +kernel)

end HR
end FTQC
