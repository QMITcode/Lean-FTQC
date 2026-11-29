/-
# Summary: level-two end-to-end fault tolerance (quantum semantics)

`Q.L2.faultTolerant2`: the level-two concatenated logical Bell-pair check
`C2 = conc Bell1.circ` (21,945 qubits, 304 ticks; every operation and every idle a fault
location) with the level-two decoder `D2B` satisfies `FaultTolerant C2 D2B 0 U2` with
`U2 p = C(|C2.locs|, 3) p³`: any two faults are harmless.

The route: compositional detectors (`C2_detector`); failure only on `Bad2` (`C2_fail_le`); the
gadget lemma with admissible pairs (`loc_main`), from kernel checks on the six location templates;
a pair of faults is admissible for at most one level-one location (`overlap`, with the kernel
check `bell1_noBB`); hence `two_good` and the cover by 3-sets (`bad2_le`).

Building this file runs the level-two kernel checks (several hours, up to about 35 GB per
module). It is not part of the default target.
-/
import FTQC.Level2.BellFinal

open FTQC.Q.L2

#check @faultTolerant2
#print axioms faultTolerant2
