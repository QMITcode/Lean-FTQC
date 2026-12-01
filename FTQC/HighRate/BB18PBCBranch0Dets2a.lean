import Mathlib
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0Id_cxok : CXOkH bb18PBC0IdCirc :=
  packedCxOK_sound bb18PBC0IdCirc (by decide) (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

theorem bb18PBC0Id_ord : prepTOrderOK bb18PBC0IdCirc.locs = true :=
  packedPrepTOrder_sound _ (by decide) (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

theorem bb18PBC0Id_noPrepT_all : (bb18PBC0IdCirc.locs.all fun op => !op.isPrepT) = true :=
  packedNoPrepT_sound (by decide) bb18PBC0IdCirc.locs bb18PBC0Id_packed_eq (by decide +kernel)

theorem bb18PBC0Id_dets_c0 :
    detsOKH bb18PBC0IdCirc.locs (bb18PBC0SynRows.take 60) (bb18PBC0SynCerts.take 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

end HR
end FTQC
