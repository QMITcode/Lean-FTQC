import Mathlib
import FTQC.HighRate.BB18PBCBranch1Data
import FTQC.HighRate.BB18PBCBranch0Data

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC1_w0DpRange_1 :
    dpRangeSpec 2000 5600 bb18PBC1SkipIdxs 0 209 bb18PBCW0SynRows [(bb18PBC1OutRows)[1]'(by decide)]
      bb18PBCW0BST.lookup bb18PBC1PackedLit = true :=
  fastDpRange_sound (n := 209) (lo := 2000) (hi := 5600)
    bb18PBC1SkipIdxs bb18PBCW0SynRows [(bb18PBC1OutRows)[1]'(by decide)] bb18PBCW0BST bb18PBC1PackedLit (by decide +kernel)

end HR
end FTQC
