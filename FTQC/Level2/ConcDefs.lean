/-
# Level 2, part 4: the concatenated circuit

Gadget templates are lists of 16 ticks of operations on local qubits (`OpN`, natural-number
indices). An instance is a template together with the global index of each local qubit. Every
level-1 tick `k` becomes a macro step of 16 ticks. Its instances are:

* for each operation of tick `k`, its rectangle: `gotoZ`/`gotoX` on the data block and the
  4 extra qubits of a preparation; `cx` on two data blocks; `measZ`/`measX` on one data block;
* for each output block of a non-measurement operation, and for each idle of tick `k`, a Steane
  error correction (template `ec`) on the data block and a fresh 22-qubit ancilla slot.

Qubit layout for a level-1 circuit on `n1` qubits: data block of level-1 qubit `q` at
`7q, …, 7q+6`; extra qubits of its preparation at `7 n1 + 4q, …`; ancilla slot `e` at
`11 n1 + 22 e, …`. `concN C1 = 11 n1 + 22 · (number of error corrections)`.
-/
import FTQC.Level2.Ticks

namespace FTQC

namespace Q

namespace L2

/-- operations on local qubits -/
inductive OpN where
  | pZ (q : ℕ)
  | pX (q : ℕ)
  | cx (c t : ℕ)
  | mZ (q : ℕ)
  | mX (q : ℕ)
  deriving DecidableEq, Repr

/-- the global qubit of local qubit `i` under the map `mp` -/
def gq {N : ℕ} [NeZero N] (mp : List ℕ) (i : ℕ) : Fin N := Fin.ofNat N (mp.getD i 0)

/-- an operation placed by the map `mp` -/
def OpN.toOp {N : ℕ} [NeZero N] (mp : List ℕ) : OpN → Op N
  | .pZ q => .prepZ (gq mp q)
  | .pX q => .prepX (gq mp q)
  | .cx c t => .cx (gq mp c) (gq mp t)
  | .mZ q => .measZ (gq mp q)
  | .mX q => .measX (gq mp q)

/-- the qubits of a data block -/
def dataMap (q : ℕ) : List ℕ := (List.range 7).map (7 * q + ·)

/-- data block and the 4 extra qubits of a preparation -/
def prepMap (n1 q : ℕ) : List ℕ := dataMap q ++ (List.range 4).map (7 * n1 + 4 * q + ·)

/-- ancilla slot `e` -/
def slotMap (n1 e : ℕ) : List ℕ := (List.range 22).map (11 * n1 + 22 * e + ·)

/-- data block and ancilla slot `e` of an error correction -/
def ecMap (n1 q e : ℕ) : List ℕ := dataMap q ++ slotMap n1 e

/-- a correction step of a template: after relative tick `tick`, read the parities of the
X part over the template rows with indices `keys` (bit `i` of the key from `keys[i]`), look the key
up in `table`, and add the resulting 7-bit mask, in the X sector (`zsec = false`) or the Z sector,
to the block of local qubits `target, …, target + 6` -/
structure CStep where
  tick : ℕ
  keys : List ℕ
  table : List (ℕ × ℕ)
  target : ℕ
  zsec : Bool
  deriving Repr

/-- a certificate of a location template: a target pattern `(tx, tz)` (bitmasks over local
qubits), the level-1 preimage `(ax, az)` (bitmasks over the location's level-1 qubits), the
stabilizer generators of the input blocks used (`6 b + g`: block `b`, generators `0..2` of X type,
`3..5` of Z type) and a Z mask `f` on qubits prepared inside the template -/
structure LCert where
  tx : ℕ
  tz : ℕ
  ax : ℕ
  az : ℕ
  gens : List ℕ
  f : ℕ
  deriving Repr

/-- an instance: template ticks, template detector rows (local qubits), template correction
steps, qubit map -/
abbrev Inst := List (List OpN) × List (List ℕ) × List CStep × List ℕ

end L2

end Q

end FTQC
