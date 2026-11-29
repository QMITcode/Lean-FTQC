/-
# Level 2: the gadget checks, decided by the kernel

For each of the six location types: `silentOK`, `zeroOK`, `singleOK_t` for every tick, and
`residOK_o` for every input block (in separate modules, checked in parallel).
-/
import FTQC.Level2.GadgetCheck_pz
import FTQC.Level2.GadgetCheck_px
import FTQC.Level2.GadgetCheck_cx0
import FTQC.Level2.GadgetCheck_cx1
import FTQC.Level2.GadgetCheck_cx2
import FTQC.Level2.GadgetCheck_cx3
import FTQC.Level2.GadgetCheck_id
import FTQC.Level2.GadgetCheck_mz
import FTQC.Level2.GadgetCheck_mx
