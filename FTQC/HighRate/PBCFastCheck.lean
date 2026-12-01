/-
# Sparse-Support Detector Bit Evaluator for Large-Block Checks

Provides `fastDetBitsN` (filtering nonzero support bits of `u` below `n`) and
`fastCheckBadPairWitness`, proved extensionally equal to `detBitsN` / `packedCheckBadPairWitness`.
Used by `BB18PBCBranch0` and `BB18PBCBranch1` (`n = 209`) without invalidating
upstream `PBCHelpers` or `*Data` artifacts.
-/
import Mathlib
import FTQC.HighRate.SymmetryDP

namespace FTQC
namespace HR

open Q

/-- Nonzero bit indices of `u` strictly below `n`. -/
def parPosList (n u : ℕ) : List ℕ :=
  (List.range n).filter fun i => u.testBit i

/-- Sparse-support evaluator equal to `detBitsN n rows u`, looping only over set bits of `u`. -/
def fastDetBitsN (n : ℕ) (rows : List ℕ) (u : ℕ) : ℕ :=
  strictNat u fun u' =>
  let pos := parPosList n u'
  rows.foldr (fun w acc => Nat.bit (pos.foldl (fun b i => xor b (w.testBit i)) false) acc) 0

private lemma foldl_xor_filter (w u : ℕ) :
    ∀ (xs : List ℕ) (b : Bool),
      (xs.filter fun i => u.testBit i).foldl (fun acc i => xor acc (w.testBit i)) b =
        xs.foldl (fun acc i => xor acc ((w &&& u).testBit i)) b
  | [], _ => rfl
  | i :: rest, b => by
    simp only [List.filter_cons, List.foldl_cons, Nat.testBit_and]
    cases hu : u.testBit i
    · simp [foldl_xor_filter]
    · simp [foldl_xor_filter]

lemma fastDetBitsN_eq (n : ℕ) (rows : List ℕ) (u : ℕ) :
    fastDetBitsN n rows u = detBitsN n rows u := by
  unfold fastDetBitsN parPosList detBitsN
  simp only [strictNat_eq]
  congr 1
  funext w acc
  congr 1
  rw [foldl_xor_filter w u (List.range n) false]
  rfl

/-- Fast `checkBadPairWitness` kernel checker using `fastDetBitsN`. -/
def fastCheckBadPairWitness (n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (fixedOffset : ℕ) (codes : List ℕ) (k1 a1 b1 k2 a2 b2 : ℕ) : Bool :=
  if hk1 : k1 < codes.length then
    if hk2 : k2 < codes.length then
      k1 != k2 &&
      maskInCode codes[k1] a1 &&
      maskInCode codes[k1] b1 &&
      maskInCode codes[k2] a2 &&
      maskInCode codes[k2] b2 &&
      (let f1 := (packedIterNH (codes.drop (k1 + 1)) (a1, b1, 0)).1
       let f2 := (packedIterNH (codes.drop (k2 + 1)) (a2, b2, 0)).1
       let fsum := f1 ^^^ f2
       let outVal := fastDetBitsN n outRows fsum ^^^ dec (fastDetBitsN n synRows fsum)
       ((List.range outRows.length).drop fixedOffset).any fun idx => outVal.testBit idx)
    else false
  else false

lemma fastCheckBadPairWitness_sound {n : ℕ} (hn : n ≤ 256) (synRows outRows : List ℕ)
    (dec : ℕ → ℕ) (fixedOffset : ℕ) (ops : List (OpH n)) (k1 a1 b1 k2 a2 b2 : ℕ)
    (h : fastCheckBadPairWitness n synRows outRows dec fixedOffset (ops.map packOp)
      k1 a1 b1 k2 a2 b2 = true) :
    checkBadPairWitness n synRows outRows dec fixedOffset ops k1 a1 b1 k2 a2 b2 = true := by
  apply packedCheckBadPairWitness_sound hn synRows outRows dec fixedOffset ops k1 a1 b1 k2 a2 b2
  simpa only [fastCheckBadPairWitness, packedCheckBadPairWitness, fastDetBitsN_eq] using h

end HR
end FTQC
