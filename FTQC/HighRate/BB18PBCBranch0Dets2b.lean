import Mathlib
import FTQC.HighRate.BB18PBCBranch0Dets2a

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0Id_dets_c1 :
    detsOKH bb18PBC0IdCirc.locs ((bb18PBC0SynRows.drop 60).take 60) ((bb18PBC0SynCerts.drop 60).take 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

theorem bb18PBC0Id_dets_c2 :
    detsOKH bb18PBC0IdCirc.locs ((bb18PBC0SynRows.drop 60).drop 60) ((bb18PBC0SynCerts.drop 60).drop 60) = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

theorem bb18PBC0Id_detsOK : detsOKH bb18PBC0IdCirc.locs bb18PBC0SynRows bb18PBC0SynCerts = true := by
  have h12 : detsOKH bb18PBC0IdCirc.locs (bb18PBC0SynRows.drop 60) (bb18PBC0SynCerts.drop 60) = true :=
    detsOKH_split_at bb18PBC0IdCirc.locs (bb18PBC0SynRows.drop 60) (bb18PBC0SynCerts.drop 60) 60 (by decide +kernel)
      bb18PBC0Id_dets_c1 bb18PBC0Id_dets_c2
  exact detsOKH_split_at bb18PBC0IdCirc.locs bb18PBC0SynRows bb18PBC0SynCerts 60 (by decide +kernel) bb18PBC0Id_dets_c0 h12

theorem bb18PBC0Id_fixed23OK :
    detsOKH bb18PBC0IdCirc.locs (bb18PBC0OutRows.drop 2) bb18PBC0Fixed23Certs = true :=
  packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC0Id_packed_eq]; decide +kernel)

end HR
end FTQC
