/-
# Level 2: the decoder on the frame is the level-1 decoder on decoded blocks

`G2_frame`: for insertions supported on their locations, if the correction steps pass `stepsOK`,
the decoder run with the true parities of the final frame `U` returns `G1` of the level-1
detector values of the decoded blocks of the final corrected frame `K`.
-/
import FTQC.Level2.Chain

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

lemma dot_rowP_congr (w : List ℕ) (x y : Pat N) (h : ∀ q : Fin N, q.val ∈ w → x q = y q) :
    dot (rowP w) x = dot (rowP w) y := by
  unfold dot
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.val ∈ w
  · rw [h q hq]
  · simp [rowP, hq]

/-- the level-1 record of decoded blocks -/
def rec1 [NeZero N] (n1 : ℕ) (K : Pat N) : Pat n1 := fun q => recBit K q.val

lemma dot_toPat_fun (w : ℕ) (f : ℕ → ZMod 2) : ∀ n : ℕ,
    dot (toPat n w) (fun q : Fin n => f q.val) = (((List.range n).filter fun q => w.testBit q).map f).sum := by
  intro n
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    unfold dot at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, toPat] at ih ⊢
    rw [ih, List.range_succ, List.filter_append, List.map_append, List.sum_append]
    congr 1
    by_cases h : w.testBit n <;> simp [h]

lemma detBits_rec1 [NeZero N] (n1 : ℕ) (rows1 : List ℕ) (K : Pat N) :
    detBits rows1 (rec1 n1 K) = rows1.foldr (fun w acc => Nat.bit (decide
      ((((List.range n1).filter fun q => w.testBit q).map fun q => recBit K q).sum = 1)) acc) 0 := by
  unfold detBits rec1
  congr 1
  funext w acc
  rw [dot_toPat_fun w (recBit K) n1]

end L2

end Q

end FTQC
