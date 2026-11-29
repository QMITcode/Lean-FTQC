/-
# Level 2: the single-fault check, on a simpler set of locations

`locsAt L t`: the operations of tick `t`, and every local qubit the tick does not touch and the
template has not measured before (a superset of the idles that can occur in the circuit).
`paulisOn2 qs`: the nonzero pairs of masks on the sublists of `qs`. `singleOK2_t`: a single fault
at tick `t` on one of these locations, with zero input, has zero main decoded insertion.
-/
import FTQC.Level2.GadgetDefs

namespace FTQC

namespace Q

namespace L2

/-- the mask of the qubits touched by a list of local operations -/
def touchMask (tk : List OpN) : ℕ := (tk.flatMap OpN.idx).foldr (fun i m => m ||| 2 ^ i) 0

/-- the qubit a local operation measures -/
def measIdx : OpN → List ℕ
  | .mZ i => [i]
  | .mX i => [i]
  | _ => []

/-- the mask of the qubits measured by a list of local operations -/
def measMask (ops : List OpN) : ℕ := (ops.flatMap measIdx).foldr (fun i m => m ||| 2 ^ i) 0

/-- the locations of a type at tick `t` -/
def locsAt (L : LType) (t : ℕ) : List (List ℕ) :=
  let tk := L.tpl.getD t []
  (tk.map OpN.idx) ++ (((List.range L.m).filter fun i =>
    !(measMask (L.tpl.take t).flatten).testBit i && !(touchMask tk).testBit i).map fun i => [i])

/-- the masks of the sublists of a list of local qubits -/
def subMasks (qs : List ℕ) : List ℕ := qs.sublists.map rowMask

/-- the non-identity Paulis on a list of local qubits, as mask pairs -/
def paulisOn2 (qs : List ℕ) : List (ℕ × ℕ) :=
  ((subMasks qs).flatMap fun x => (subMasks qs).map fun z => (x, z)).filter (· != (0, 0))

/-- single faults at tick `t` with zero input -/
def singleOK2_t (L : LType) (t : ℕ) : Bool :=
  (locsAt L t).all fun qs => (paulisOn2 qs).all fun p =>
    mainM L (mdec L.blk (mKfrom L (fun j => if j = t then p else (0, 0)) (0, 0) t (16 - t))) == (0, 0)

end L2

end Q

end FTQC
