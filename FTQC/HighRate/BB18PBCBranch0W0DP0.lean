import Mathlib
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0_w0DpRange_0 :
    dpRangeSpec 0 2000 bb18PBC0SkipIdxs 0 209 bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)]
      bb18PBCW0BST.lookup bb18PBC0PackedLit = true :=
  fastDpRange_sound (n := 209) (lo := 0) (hi := 2000)
    bb18PBC0SkipIdxs bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)] bb18PBCW0BST bb18PBC0PackedLit (by decide +kernel)

end HR
end FTQC
