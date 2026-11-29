/-
# Summary: an end-to-end fault-tolerance theorem with quantum semantics

Restatements only; nothing new is proved here.

**The statement** (`FTQC/Quantum/Defs.lean`, `Q.FaultTolerant`). A circuit is a list of ticks of
CSS operations (|0⟩ and |+⟩ preparations, CX, Z and X measurements); every live qubit not acted
on in a tick idles; every operation, idles included, is a fault location. The semantics is
quantum mechanics: state vectors of the qubits and of an arbitrary finite environment,
Hadamards for X-basis preparation and measurement, Born-rule probabilities of the final record.
The noise: a random set `F` of faulty locations with any local-stochastic law of weight `p`
(`Pr[G ⊆ F] ≤ p^|G|`, faults need not be independent); given `F`, each faulty location applies
after its operation an arbitrary isometry of its qubits and the environment, chosen by an
adversary that knows `F`. `FaultTolerant C D ans U` says: `C` is valid, and for every
environment, normalized environment state, admissible adversary and law, the probability that
the classical decoder `D` applied to the record differs from `ans` is at most `U p`.

**The reduction** (`FTQC/Quantum/{Pauli,Shift,Noise}.lean`).
* `Q.shift`: a run with Pauli insertions is a signed Pauli times the ideal run.
* `Q.detector`: a Z-type pattern that propagates to the pure Z-type pattern `w` with sign `+`
  makes `w · r = 0` on every record of the ideal run.
* `Q.localOp_lift`, `Q.runK_mem_span`: an arbitrary local operator expands in Paulis on its
  qubits; the noisy run lies in the span of Pauli-inserted runs tensored with environment
  vectors.
* `Q.failProb_le`: if every Pauli insertion supported on a fault set outside `Bad` decodes to
  `ans` on every record of nonzero amplitude, then the failure probability is at most `Pr[Bad]`.

**Level one from finite checks** (`FTQC/Quantum/{Check,Single,DP}.lean`). `Q.ft_of_checks`:
certified detector rows, a decoder that returns `ans` without faults, and an accepting backward
pass over the locations (every single-location Pauli decodes to `ans`) give
`FaultTolerant C (decoderB rows G) ans (fun p => C(N, 2) p²)`.

**The instance** (`FTQC/Quantum/Bell1*.lean`). `Q.Bell1.faultTolerant`: the logical Bell-pair
check on the Steane code (77 qubits, 19 ticks, 826 locations of which 462 idles,
zero-postselection Goto preparations, one round of Steane error correction, Z_L Z_L measured
through a third block, X_L X_L read from the X-basis readout of both blocks) is fault tolerant
with `U p = 340725 p²`. `Q.Bell1.nv_twoFaults`: two X faults at the readout of block C make the
answer wrong with positive probability under the independent law, for every `0 < p < 1`.
-/
import FTQC.Quantum.Bell1NV
import FTQC.Quantum.Planted.Refusals

namespace FTQC

#check @Q.shift
#check @Q.detector
#check @Q.localOp_lift
#check @Q.runK_mem_span
#check @Q.failProb_le
#check @Q.ft_of_checks
#check @Q.Bell1.faultTolerant
#check @Q.Bell1.nv_law
#check @Q.Bell1.nv_normalized
#check @Q.Bell1.nv_noiseless
#check @Q.Bell1.nv_twoFaults
#check @Q.PlantedHook.hook_refused
#check @Q.PlantedDet.det_refused

#print axioms Q.Bell1.faultTolerant
#print axioms Q.Bell1.nv_twoFaults
#print axioms Q.PlantedHook.hook_refused

end FTQC
