/-
# Level 2: the gadget checks of the cover argument (definitions)

On bitmasks, per location type (the Python mirror is `proto/check_gadget.py`):

* `mdelta L u ins`: the decoded level-1 insertion of the location: the decoded output blocks of the
  local corrected frame, plus the level-1 push of the decoded input blocks; `mainM` keeps its
  main part.
* `silentOK`: every encoded logical and stabilizer generator of an input block changes no key,
  propagates to codewords on the output blocks, and shifts the decoded outputs by the level-1
  push of its logical value.
* `singleOK_t`: a single fault at tick `t` (any Pauli on one location: an operation, or a live untouched qubit)
  with zero input gives a decoded insertion with zero main part.
* `residOK_o`: a weight-≤1 residual on one input block, with no fault, gives zero decoded insertion.
-/
import FTQC.Level2.LocalProc

namespace FTQC

namespace Q

namespace L2

/-- the decoded blocks of a pair of masks: bit `i` from block `blk[i]` -/
def mdec (blk : List ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  ((blk.map fun o => Dec (v.1 / 2 ^ o % 128)).foldr Nat.bit 0,
   (blk.map fun o => Dec (v.2 / 2 ^ o % 128)).foldr Nat.bit 0)

/-- the decoded level-1 insertion of a location type -/
def mdelta (L : LType) (u : ℕ × ℕ) (ins : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let v := mK L ins u 16
  let o := mdec L.blk v
  let a := if L.inb = [] then (0, 0) else mdec L.blk u
  let pa := mprop L.l1 a
  (o.1 ^^^ pa.1, o.2 ^^^ pa.2)

/-- the main part -/
def mainM (L : LType) (d : ℕ × ℕ) : ℕ × ℕ :=
  if L.kinds = 1 then (d.1, 0) else if L.kinds = 2 then (0, d.2) else d

/-- plain propagation through the first `t` ticks -/
def plainM (L : LType) (t : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := mprop ((L.tpl.take t).flatten) w

/-- the codewords of the Steane code, as 7-bit masks -/
def codes : List ℕ := (List.range 128).filter fun x => syn x == 0

/-- every codeword of every input block, in each sector -/
def inCodes (L : LType) : List (ℕ × ℕ) :=
  L.inb.flatMap fun o => codes.flatMap fun c => [(c * 2 ^ o, 0), (0, c * 2 ^ o)]

/-- a 7-bit block is a codeword -/
def isCode (x : ℕ) : Bool := syn (x % 128) == 0

/-- the input codewords are silent, propagate to codewords, and shift the decoded outputs -/
def silentOK (L : LType) : Bool :=
  (inCodes L).all fun w =>
    (L.steps.all fun s => s.keys.all fun i =>
      !parN L.m (rowMask (L.rows.getD i []) &&& (plainM L (s.tick + 1) w).1)) &&
    (let v := plainM L 16 w
     (L.blk.all fun o => isCode (v.1 / 2 ^ o) && isCode (v.2 / 2 ^ o)) &&
     mdec L.blk v == mprop L.l1 (mdec L.blk w))

/-- the zero key reads no correction -/
def zeroOK (L : LType) : Bool := L.steps.all fun s => lookupT 0 s.table % 128 == 0

/-- the locations of a type: the operations of each tick, and the idles of the live untouched
qubits (input blocks and qubits prepared before, not yet measured) -/
def liveLocs (L : LType) : List (ℕ × List ℕ) :=
  let start : ℕ := (L.inb.map fun o => 127 * 2 ^ o).foldr (· ||| ·) 0
  ((List.range 16).foldl (fun (acc : List (ℕ × List ℕ) × ℕ × ℕ) t =>
    let tk := L.tpl.getD t []
    let touched := (tk.flatMap OpN.idx).foldr (fun i m => m ||| 2 ^ i) 0
    let ops := tk.map fun op => (t, op.idx)
    let idl := ((List.range L.m).filter fun i =>
      acc.2.1.testBit i && !acc.2.2.testBit i && !touched.testBit i).map fun i => (t, [i])
    let pm := tk.foldr (fun op m => match op with
      | .pZ i => m ||| 2 ^ i | .pX i => m ||| 2 ^ i | _ => m) acc.2.1
    let mm := tk.foldr (fun op m => match op with
      | .mZ i => m ||| 2 ^ i | .mX i => m ||| 2 ^ i | _ => m) acc.2.2
    (acc.1 ++ ops ++ idl, pm, mm)) ([], start, 0)).1

/-- the non-identity Paulis on a list of local qubits, as mask pairs -/
def paulisOn (qs : List ℕ) : List (ℕ × ℕ) :=
  ((List.range (4 ^ qs.length)).drop 1).map fun code =>
    (qs.zipIdx.foldr (fun p acc =>
      let c := (code / 4 ^ p.2) % 4
      ((if c % 2 = 1 then acc.1 ||| 2 ^ p.1 else acc.1),
       (if c / 2 = 1 then acc.2 ||| 2 ^ p.1 else acc.2))) (0, 0))

/-- single faults at tick `t` with zero input: the frame is zero before the fault, so the run
starts at tick `t` -/
def singleOK_t (L : LType) (t : ℕ) : Bool :=
  ((liveLocs L).filter fun tq => tq.1 == t).all fun tq => (paulisOn tq.2).all fun p =>
    mainM L (mdec L.blk (mKfrom L (fun j => if j = t then p else (0, 0)) (0, 0) t (16 - t))) == (0, 0)

/-- weight-≤1 residuals on input block `o`, no fault -/
def residOK_o (L : LType) (o : ℕ) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    let ex := if a = 0 then 0 else 2 ^ (o + a - 1)
    let ez := if b = 0 then 0 else 2 ^ (o + b - 1)
    mdelta L (ex, ez) (fun _ => (0, 0)) == (0, 0)

end L2

end Q

end FTQC
