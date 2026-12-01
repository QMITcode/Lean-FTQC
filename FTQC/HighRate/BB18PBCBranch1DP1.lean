import Mathlib
import FTQC.HighRate.BB18PBCBranch1Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC1_dpRange_1 :
    dpRangeSpec 900 1900 bb18PBC1SkipIdxs 0 209 bb18PBC1SynRows bb18PBC1OutRows bb18PBC1SynBST.lookup bb18PBC1PackedLit = true :=
  fastDpRange_sound (n := 209) (lo := 900) (hi := 1900)
    bb18PBC1SkipIdxs bb18PBC1SynRows bb18PBC1OutRows bb18PBC1SynBST bb18PBC1PackedLit (by decide +kernel)

end HR
end FTQC
