/-
# Level 2, part 2: the Steane code on 7-bit masks

The code in the coordinates of Goto's preparation circuit: stabilizer rows `15, 54, 108`
(qubits {0,1,2,3}, {1,2,4,5}, {2,3,5,6}), the same rows for X and Z checks (the code is
self-dual), logical operator on all seven qubits. A block pattern is a number `< 128`.

* `syn`, `dec`, `lg`, `Dec`: syndrome, table decoder, logical parity, decoded logical error.
* `perfect`: for any input `g` and syndrome shift `s`, `g + dec(syn g + s)` differs from `dec s`
  by a codeword. This is why the residual of an error-correction output depends only on that
  correction's own faults.
* `Dec_codeword`: adding a codeword `c` adds its logical parity to the decoded error.
* `dec_correct`: errors of weight at most one are corrected exactly.
All by kernel computation over the 128 patterns.
-/
import FTQC.Level2.Frames

namespace FTQC

namespace Q

namespace L2

/-- the stabilizer rows -/
def hrows : List ℕ := [15, 54, 108]

/-- the syndrome of a 7-bit pattern -/
def syn (e : ℕ) : ℕ := (hrows.zipIdx.map fun hj => if parN 7 (hj.1 &&& e) then 2 ^ hj.2 else 0).sum

/-- the table decoder: the weight-≤1 pattern of each syndrome -/
def dec (s : ℕ) : ℕ := [0, 1, 16, 2, 64, 8, 32, 4].getD s 0

/-- the logical parity -/
def lg (e : ℕ) : Bool := parN 7 e

/-- the decoded logical error -/
def Dec (e : ℕ) : Bool := lg (e ^^^ dec (syn e))

/-- the 7-bit masks -/
def masks : List ℕ := List.range 128

theorem syn_lt : ∀ e ∈ masks, syn e < 8 := by decide +kernel

theorem syn_xor : ∀ a ∈ masks, ∀ b ∈ masks, syn (a ^^^ b) = syn a ^^^ syn b := by decide +kernel

theorem dec_lt : ∀ s ∈ List.range 8, dec s < 128 := by decide +kernel

theorem syn_dec : ∀ s ∈ List.range 8, syn (dec s) = s := by decide +kernel

theorem dec_correct : ∀ e ∈ masks, (Nat.bitIndices e).length ≤ 1 → dec (syn e) = e := by
  decide +kernel

theorem perfect : ∀ g ∈ masks, ∀ s ∈ List.range 8,
    syn ((g ^^^ dec (syn g ^^^ s)) ^^^ dec s) = 0 := by decide +kernel

theorem Dec_codeword : ∀ c ∈ masks, syn c = 0 → ∀ e ∈ masks,
    Dec (c ^^^ e) = xor (lg c) (Dec e) := by decide +kernel

theorem lg_xor : ∀ a ∈ masks, ∀ b ∈ masks, lg (a ^^^ b) = xor (lg a) (lg b) := by decide +kernel

theorem Dec_small : ∀ e ∈ masks, (Nat.bitIndices e).length ≤ 1 → Dec e = false := by
  decide +kernel

end L2

end Q

end FTQC
