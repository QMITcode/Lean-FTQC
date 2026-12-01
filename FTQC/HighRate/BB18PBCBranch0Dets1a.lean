import Mathlib
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0_cxok : CXOkH bb18PBC0Circ :=
  packedCxOK_sound bb18PBC0Circ (by decide) (by rw [bb18PBC0_packed_eq]; decide +kernel)

theorem bb18PBC0_ord : prepTOrderOK bb18PBC0Circ.locs = true :=
  packedPrepTOrder_sound _ (by decide) (by rw [bb18PBC0_packed_eq]; decide +kernel)

theorem bb18PBC0_dets_c0 :
    detsOKH bb18PBC0Circ.locs (bb18PBC0SynRows.take 60) (bb18PBC0SynCerts.take 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC0_packed_eq]; decide +kernel)

end HR
end FTQC
