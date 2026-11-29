/-
# Level 2: corrected frames and the level-2 decoder

A global correction step is a template step placed in the circuit: a tick, key rows (lists of
qubits), a table, a target block (7 qubits) and a sector.

* `Kproc C gs ins`: the corrected frame after each tick: push through the tick's operations,
  add the tick's insertions, then add every correction of the tick, each read from the frame
  before the tick's corrections. With no steps it is the plain frame (`Kproc_nil`).
* `Vproc C gs o`: the decoder's own frame of corrections, given a parity oracle `o` for the
  record: the key of a step reads `o w + w · V`.
* `G2 C gs rows1 G1 o`: the level-2 decoder: run `Vproc`, decode every level-1 record bit from
  the oracle and the corrections, form the level-1 detector values of `rows1`, apply `G1`.
-/
import FTQC.Level2.Dets2
import FTQC.Level2.Steane
import FTQC.Level2.Conc

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

/-- a correction step in the circuit -/
structure GStep where
  tick : ℕ
  keys : List (List ℕ)
  table : List (ℕ × ℕ)
  target : List ℕ
  zsec : Bool

/-- the key read from an X part `x` -/
def keyN (s : GStep) (x : Pat N) : ℕ :=
  s.keys.foldr (fun w acc => Nat.bit (decide (dot (rowP w) x = 1)) acc) 0

/-- the pattern of a 7-bit mask on a block -/
def blockPat (target : List ℕ) (m : ℕ) : Pat N :=
  fun q => if (List.range 7).any (fun i => m.testBit i && target.getD i 0 == q.val) then 1 else 0

/-- the correction of a step for a key -/
def corrPat (s : GStep) (key : ℕ) : Pat N × Pat N :=
  if s.zsec then (0, blockPat s.target (lookupT key s.table))
  else (blockPat s.target (lookupT key s.table), 0)

/-- the operations of tick `t` -/
def tickOps (C : Circuit N) (t : ℕ) : List (Op N) := C.ticks.getD t []

/-- the corrections of tick `t`, read from `K` -/
def corrAt (gs : List GStep) (t : ℕ) (K : Pat N × Pat N) : Pat N × Pat N :=
  ((gs.filter fun s => s.tick == t).map fun s => corrPat s (keyN s K.1)).sum

/-- **the corrected frame** after `t` ticks, with insertions `ins t` in tick `t` -/
def Kproc (C : Circuit N) (gs : List GStep) (ins : ℕ → Pat N × Pat N) : ℕ → Pat N × Pat N
  | 0 => 0
  | t + 1 =>
    let K' := propPat (tickOps C t) (Kproc C gs ins t) + ins t
    K' + corrAt gs t K'

lemma Kproc_nil_succ (C : Circuit N) (ins : ℕ → Pat N × Pat N) (t : ℕ) :
    Kproc C [] ins (t + 1) = propPat (tickOps C t) (Kproc C [] ins t) + ins t := by
  simp [Kproc, corrAt]

/-- the key read through an oracle -/
def keyO (s : GStep) (o : List ℕ → ZMod 2) (x : Pat N) : ℕ :=
  s.keys.foldr (fun w acc => Nat.bit (decide (o w + dot (rowP w) x = 1)) acc) 0

/-- the corrections of tick `t`, read through the oracle -/
def corrO (gs : List GStep) (t : ℕ) (o : List ℕ → ZMod 2) (V : Pat N × Pat N) : Pat N × Pat N :=
  ((gs.filter fun s => s.tick == t).map fun s => corrPat s (keyO s o V.1)).sum

/-- **the decoder's frame of corrections** -/
def Vproc (C : Circuit N) (gs : List GStep) (o : List ℕ → ZMod 2) : ℕ → Pat N × Pat N
  | 0 => 0
  | t + 1 =>
    let V' := propPat (tickOps C t) (Vproc C gs o t)
    V' + corrO gs t o V'

/-- the syndrome of block `q` (data qubits `7q, …, 7q+6`) read through the oracle and `V` -/
def blockSyn (o : List ℕ → ZMod 2) (V : Pat N) (q : ℕ) : ℕ :=
  ((hrows.map fun h => ((List.range 7).filter fun i => h.testBit i).map (7 * q + ·))).foldr
    (fun w acc => Nat.bit (decide (o w + dot (rowP w) V = 1)) acc) 0

/-- the decoded value of level-1 row `w1` (a bitmask over level-1 qubits): the encoded row's
parity, plus, for every block in it, the logical parity of the corrections and of the decoder's
last correction of the readout -/
def val1 (n1 : ℕ) (o : List ℕ → ZMod 2) (V : Pat N) (w1 : ℕ) : ZMod 2 :=
  o (encRow n1 w1) + (((List.range n1).filter fun q => w1.testBit q).map fun q =>
    dot (rowP (dataMap q)) V + zb (lg (dec (blockSyn o V q)))).sum

/-- **the level-2 decoder** -/
def G2 (C : Circuit N) (gs : List GStep) (n1 : ℕ) (rows1 : List ℕ) (G1 : ℕ → ℕ)
    (o : List ℕ → ZMod 2) : ℕ :=
  let V := (Vproc C gs o C.ticks.length).1
  G1 (rows1.foldr (fun w acc => Nat.bit (decide (val1 n1 o V w = 1)) acc) 0)

/-- **the level-2 decoder on records**: the oracle answers parities over the rows `R` only -/
noncomputable def D2 (C : Circuit N) (gs : List GStep) (n1 : ℕ) (rows1 : List ℕ) (G1 : ℕ → ℕ)
    (R : List (List ℕ)) (r : Pat N) : ℕ :=
  G2 C gs n1 rows1 G1 (fun w => if w ∈ R then dot (rowP w) r else 0)

/-- `D2` depends on the record only through its parities over `R` -/
theorem D2_congr (C : Circuit N) (gs : List GStep) (n1 : ℕ) (rows1 : List ℕ) (G1 : ℕ → ℕ)
    (R : List (List ℕ)) (r r0 : Pat N) (h0 : ∀ w ∈ R, dot (rowP w) r0 = 0) :
    D2 C gs n1 rows1 G1 R (r + r0) = D2 C gs n1 rows1 G1 R r := by
  unfold D2
  congr 1
  funext w
  split_ifs with hw
  · rw [dot_add_right, h0 w hw, add_zero]
  · rfl

end L2

end Q

end FTQC
