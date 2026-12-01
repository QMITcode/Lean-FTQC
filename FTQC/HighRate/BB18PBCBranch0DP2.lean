import Mathlib
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0_dpRange_2 :
    dpRangeSpec 1900 3000 bb18PBC0SkipIdxs 0 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit = true :=
  fastDpRange_sound (n := 209) (lo := 1900) (hi := 3000)
    bb18PBC0SkipIdxs bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST bb18PBC0PackedLit (by decide +kernel)

end HR
end FTQC
