/-
# Level 2: the concatenation map (continued)
-/
import FTQC.Level2.Locs

namespace FTQC

namespace Q

namespace L2

variable {n1 : ℕ}

/-- the location type of a level-1 location -/
def ltypeOf : Op n1 → LType
  | .prepZ _ => LT_pz
  | .prepX _ => LT_px
  | .cx _ _ => LT_cx
  | .idle _ => LT_id
  | .measZ _ => LT_mz
  | .measX _ => LT_mx

/-- the level-2 qubits of a level-1 location (local qubit `i` is entry `i`), with ancilla slots
from `e` -/
def locMap (n1 e : ℕ) : Op n1 → List ℕ
  | .prepZ q => prepMap n1 q.val ++ slotMap n1 e
  | .prepX q => prepMap n1 q.val ++ slotMap n1 e
  | .cx c t => dataMap c.val ++ dataMap t.val ++ slotMap n1 e ++ slotMap n1 (e + 1)
  | .idle q => ecMap n1 q.val e
  | .measZ q => dataMap q.val
  | .measX q => dataMap q.val

/-- the number of ancilla slots of a location -/
def nslots : Op n1 → ℕ
  | .prepZ _ => 1
  | .prepX _ => 1
  | .cx _ _ => 2
  | .idle _ => 1
  | .measZ _ => 0
  | .measX _ => 0

/-- the instance of one level-1 location (its rectangle followed by the error corrections of its
output blocks, as one combined template), with ancilla slots from `e`; returns the number of
slots used -/
def opInsts (n1 : ℕ) (e : ℕ) (o : Op n1) : List Inst × ℕ :=
  ([((ltypeOf o).tpl, (ltypeOf o).rows, (ltypeOf o).steps, locMap n1 e o)], nslots o)

/-- the instances of a list of level-1 operations -/
def listInsts (n1 : ℕ) : ℕ → List (Op n1) → List Inst × ℕ
  | _, [] => ([], 0)
  | e, op :: ops =>
    let a := opInsts n1 e op
    let b := listInsts n1 (e + a.2) ops
    (a.1 ++ b.1, a.2 + b.2)

/-- the operations and idles of every level-1 tick (`C1.locs` is their concatenation) -/
def macroList (C1 : Circuit n1) : List (List (Op n1)) :=
  C1.ticks.zipIdx.map fun p => p.1 ++ C1.idles p.2 p.1

/-- the instances of every macro step, with ancilla slots from `e` -/
def macroInsts (n1 : ℕ) : ℕ → List (List (Op n1)) → List (List Inst) × ℕ
  | _, [] => ([], 0)
  | e, ops :: rest =>
    let a := listInsts n1 e ops
    let b := macroInsts n1 (e + a.2) rest
    (a.1 :: b.1, a.2 + b.2)

/-- the number of error corrections -/
def nSlots (C1 : Circuit n1) : ℕ := (macroInsts n1 0 (macroList C1)).2

/-- the number of level-2 qubits -/
def concN (C1 : Circuit n1) : ℕ := 11 * n1 + 22 * nSlots C1

/-- the ticks of one macro step -/
def macroTicks {N : ℕ} [NeZero N] (insts : List Inst) : List (List (Op N)) :=
  (List.range 16).map fun j => insts.flatMap fun I => (I.1.getD j []).map (OpN.toOp I.2.2.2)

/-- **The concatenated circuit.** -/
def conc (C1 : Circuit n1) [NeZero (concN C1)] : Circuit (concN C1) :=
  ⟨(macroInsts n1 0 (macroList C1)).1.flatMap macroTicks⟩

/-- the instances of the whole concatenated circuit -/
def allInsts (C1 : Circuit n1) : List Inst := (macroInsts n1 0 (macroList C1)).1.flatten

/-- the encoded image of a level-1 row (a bitmask over level-1 qubits): the data qubits of the
blocks in it -/
def encRow (n1 : ℕ) (w : ℕ) : List ℕ := ((List.range n1).filter fun q => w.testBit q).flatMap dataMap

/-- **The level-2 detector rows**: the template rows of every instance, placed, followed by the
encoded level-1 rows -/
def rows2 (C1 : Circuit n1) (rows1 : List ℕ) : List (List ℕ) :=
  (allInsts C1).flatMap (fun I => I.2.1.map fun r => r.map fun i => I.2.2.2.getD i 0) ++
    rows1.map (encRow n1)

end L2

end Q

end FTQC
