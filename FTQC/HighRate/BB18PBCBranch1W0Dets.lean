import Mathlib
import FTQC.HighRate.BB18PBCBranch1Data
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC1_w0DetsOK : detsOKH bb18PBC1Circ.locs bb18PBCW0SynRows bb18PBCW0SynCerts = true := by
  have h0 : detsOKH bb18PBC1Circ.locs (bb18PBCW0SynRows.take 60) (bb18PBCW0SynCerts.take 60) = true :=
    packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC1_packed_eq]; decide +kernel)
  have h1 : detsOKH bb18PBC1Circ.locs (bb18PBCW0SynRows.drop 60) (bb18PBCW0SynCerts.drop 60) = true :=
    packedVecDetsOKH_sound (by decide) _ _ _ (by rw [bb18PBC1_packed_eq]; decide +kernel)
  exact detsOKH_split_at bb18PBC1Circ.locs bb18PBCW0SynRows bb18PBCW0SynCerts 60 (by decide +kernel) h0 h1

end HR
end FTQC
