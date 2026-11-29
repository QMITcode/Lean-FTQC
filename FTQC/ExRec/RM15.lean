/-
A finite fact about the fifteen-qubit Reed-Muller code used in 15-to-1 distillation.

The Z-type errors of the code are detected by four X checks whose columns are the binary
expansions of 1, ..., 15, so the syndrome of an error on wire `i` (counted from 0) is `i + 1`
and syndromes add by bitwise XOR. Every error on two wires has the syndrome of a single error
on a third wire, so a decoder that corrects single errors completes it to a weight-three
operator. There are 105 such pairs.
-/
import Mathlib

namespace FTQC

namespace ExRec

/-- Two-wire errors have the syndrome of a single error on a third wire. -/
theorem rm15_pair_third : ∀ i j : Fin 15, i ≠ j →
    ∃ k : Fin 15, k ≠ i ∧ k ≠ j ∧ (i.val + 1) ^^^ (j.val + 1) = k.val + 1 := by
  decide

/-- The number of pairs of wires. -/
theorem rm15_pairs_card :
    ((Finset.univ : Finset (Fin 15 × Fin 15)).filter (fun p => p.1 < p.2)).card = 105 := by
  decide

end ExRec

end FTQC

#print axioms FTQC.ExRec.rm15_pair_third
#print axioms FTQC.ExRec.rm15_pairs_card
