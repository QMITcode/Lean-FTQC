/-
# Level one: the fault-tolerant logical Bell-pair check on the Steane code

The circuit `Bell1.circ` (77 qubits, 19 ticks, 826 locations including 462 idles) prepares
|+⟩_L and |0⟩_L of the Steane code by zero-postselection Goto preparations (each with a flag
qubit, three check qubits and a hook-correction table), applies a transversal logical CX, runs
one round of Steane error correction on both blocks (|+⟩_L and |0⟩_L ancillas, again Goto
preparations), measures Z_L Z_L through a fresh |0⟩_L block, and measures both data blocks
transversally in the X basis. The decoder reads 51 detector parities of the record and returns
two bits: the decoded Z_L Z_L and X_L X_L. The ideal answer is `0` (both parities even).

`Bell1.faultTolerant`: for every finite environment, normalized environment state, admissible
adversary (arbitrary isometries of the faulty locations' qubits and the environment) and
local-stochastic law of weight `p`, the decoded answer is wrong with probability at most
`340725 p²` (= `C(826, 2) p²`). The finite checks are kernel computations (`decide +kernel`).
-/
import FTQC.Quantum.Bell1Checks

namespace FTQC

namespace Q

namespace Bell1

/-- the decoder: two bits, the decoded Z_L Z_L and X_L X_L parities -/
def D : Pat 77 → ℕ := decoderB rows (runDec steps outs)

/-- **Level-one end-to-end fault tolerance of the logical Bell-pair check.** -/
theorem faultTolerant : FaultTolerant circ D 0 (fun p => 340725 * p ^ 2) := by
  have h := ft_of_checks circ valid cxok rows certs (runDec steps outs) 0 dets single_ok dec_zero
  have hc : ((Nat.choose 826 2 : ℕ) : ℝ) = 340725 := by
    rw [Nat.choose_two_right]; norm_num
  rw [nLocs_eq, hc] at h
  exact h

end Bell1

end Q

end FTQC
