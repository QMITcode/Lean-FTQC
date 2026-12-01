import Mathlib
import FTQC.HighRate.BB18PBCBranch1Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC1Id_cxok : CXOkH bb18PBC1IdCirc :=
  packedCxOK_sound bb18PBC1IdCirc (by decide) (by rw [bb18PBC1Id_packed_eq]; decide +kernel)

theorem bb18PBC1Id_ord : prepTOrderOK bb18PBC1IdCirc.locs = true :=
  packedPrepTOrder_sound _ (by decide) (by rw [bb18PBC1Id_packed_eq]; decide +kernel)

theorem bb18PBC1Id_noPrepT_all : (bb18PBC1IdCirc.locs.all fun op => !op.isPrepT) = true :=
  packedNoPrepT_sound (by decide) bb18PBC1IdCirc.locs bb18PBC1Id_packed_eq (by decide +kernel)

theorem bb18PBC1Id_dets_c0 :
    detsOKH bb18PBC1IdCirc.locs (bb18PBC1SynRows.take 60) (bb18PBC1SynCerts.take 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC1Id_packed_eq]; decide +kernel)

end HR
end FTQC
