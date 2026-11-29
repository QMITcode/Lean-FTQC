/-
Stage 11A, part 1: the raw outer preparation (the leaf of an outer purification tree) as a
one-level program of the stage-9 machine (`Cc = Unit`, blocks = the 7 columns of the outer
code), and the finite checks on its encoding circuit.

The circuit (CIRCUIT_NOTES 2, 4.4): NEW inner data ancillas on the 7 blocks, three layers of
transversal CX (the outer encoder), the idles of `cones.Flow` (every block at tick 0, the unused
block of each CX layer), then two full inner EC rounds `ECa, ECb, ECa, ECb` on every block.

Column labels. BootLoops' raw zero2 circuit is `NEW plus 0 1 2; NEW zero 3 4 5 6`, then
`CX 0 3, CX 1 4, CX 2 5 | CX 0 4, CX 1 5, CX 2 6 | CX 0 6, CX 1 3, CX 2 4` (raw plus2: the
mirror). Its X-type output stabilizers are spanned by `{0,3,4,6}, {1,3,4,5}, {2,4,5,6}`; this is
NOT the labelling of `Pattern.Steane.code` (rows `{0,2,4,6}, {1,2,5,6}, {3,4,5,6}`), and it is
not the labelling of the inner leaves either: the permutation `σ` of stage 10B does not work
here (`{0,3,4,6}` goes to `{0,2,3,4}`, not in `Stb`). We rename every BootLoops column `q` by
`τ q`, where `τ q + 1` is the binary number whose bits say which of the three generators contain
`q`: `τ = (0↦0, 1↦1, 2↦3, 3↦2, 4↦6, 5↦5, 6↦4)` (an involution). Then the |+> data blocks of
zero2 are `0, 1, 3`, the CX layers are `(0,2),(1,6),(3,5) | (0,6),(1,5),(3,4) | (0,4),(1,2),(3,6)`
and the idle blocks of the CX layers are `4, 2, 5`. `zero2_ideal`, `plus2_ideal` show that the
renamed circuits prepare the |0>_L, |+>_L of `Pattern.Steane.code` on the columns.

Ops of `leafProg` (indices): `new b` = b (0..6); idles 7..13; layer 1: 14..16; idle 17;
layer 2: 18..20; idle 21; layer 3: 22..24; idle 25; ECa round 1: 26 + b; ECb round 1: 33 + b;
ECa round 2: 40 + b; ECb round 2: 47 + b. Length 54.
-/
import Mathlib
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Factory.FactoryInnerLeaf

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner

/-! ## 1. The program -/

/-- block `b` holds an inner |+> data ancilla in the raw |0>_L preparation (renamed by `τ`) -/
def pz (b : Fin 7) : Bool := decide (b.val = 0 ∨ b.val = 1 ∨ b.val = 3)

/-- kind (`true` = |+>, `false` = |0>) of the inner data ancilla of block `b` in the raw
preparation of outer kind `kind2` (`false` = |0>_L, `true` = |+>_L) -/
def dataKind (kind2 : Bool) (b : Fin 7) : Bool := if kind2 then !pz b else pz b

/-- the CX layers of the raw |0>_L circuit (control, target), renamed by `τ` -/
def lay1 : List (Fin 7 × Fin 7) := [(0, 2), (1, 6), (3, 5)]
def lay2 : List (Fin 7 × Fin 7) := [(0, 6), (1, 5), (3, 4)]
def lay3 : List (Fin 7 × Fin 7) := [(0, 4), (1, 2), (3, 6)]

/-- a CX layer; the |+>_L circuit uses the mirrored gates -/
def cxs (kind2 : Bool) (l : List (Fin 7 × Fin 7)) : List (Op (Fin 7)) :=
  l.map fun ct => if kind2 then Op.cx ct.2 ct.1 else Op.cx ct.1 ct.2

def blocks : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

/-- the encoding part: the idles of tick 0, the three CX layers with their idles -/
def midOps (kind2 : Bool) : List (Op (Fin 7)) :=
  blocks.map Op.idle ++ cxs kind2 lay1 ++ [Op.idle 4] ++ cxs kind2 lay2 ++ [Op.idle 2] ++
    cxs kind2 lay3 ++ [Op.idle 5]

/-- one inner EC half on every block -/
def ecRound (s : Bool) : List (Op (Fin 7)) := blocks.map (Op.ec s)

/-- **The raw outer preparation** of kind `kind2` as a one-level program on 7 blocks. -/
def leafProg (kind2 : Bool) : List (Op (Fin 7)) :=
  blocks.map Op.new ++ midOps kind2 ++ ecRound false ++ ecRound true ++ ecRound false ++
    ecRound true

/-- op index of the first-round EC event of sector `s` at block `b` (RAW) -/
def r1 (s : Bool) (b : Fin 7) : ℕ := (if s then 33 else 26) + b.val
/-- op index of the second-round EC event of sector `s` at block `b` (LAST) -/
def r2 (s : Bool) (b : Fin 7) : ℕ := (if s then 47 else 40) + b.val

theorem leafProg_len (kind2 : Bool) : (leafProg kind2).length = 54 := by
  cases kind2 <;> rfl

theorem midOps_len (kind2 : Bool) : (midOps kind2).length = 19 := by
  cases kind2 <;> rfl

theorem prog_new : ∀ (kind2 : Bool) (j : Fin 7), (leafProg kind2)[j.val]? = some (.new j) := by
  decide

theorem prog_mid : ∀ (kind2 : Bool) (j : Fin 19),
    (leafProg kind2)[7 + j.val]? = (midOps kind2)[j.val]? := by
  decide

theorem prog_r1 : ∀ (kind2 s : Bool) (b : Fin 7), (leafProg kind2)[r1 s b]? = some (.ec s b) := by
  decide

theorem prog_r2 : ∀ (kind2 s : Bool) (b : Fin 7), (leafProg kind2)[r2 s b]? = some (.ec s b) := by
  decide

/-- the rounds as blocks of 7 consecutive ops -/
theorem prog_round : ∀ (kind2 : Bool) (r : Fin 4) (j : Fin 7),
    (leafProg kind2)[26 + 7 * r.val + j.val]? = some (.ec (decide (r.val % 2 = 1)) j) := by
  decide

/-- the encoding part has only CX and idles -/
def isMid : Op (Fin 7) → Bool
  | .cx _ _ => true
  | .idle _ => true
  | _ => false

theorem midOps_isMid : ∀ kind2 : Bool, (midOps kind2).all isMid = true := by decide

/-! ## 2. Level-2 propagation through the encoder -/

/-- the action of a program op on the vector of the frames' logical values (sector, block):
CX propagates by the CX rule, every other op of the encoder acts trivially -/
def opAct : Op (Fin 7) → E → E
  | .cx c t, e => act (.cx c t) e
  | _, e => e

/-- propagation through a list of ops -/
def oprop (os : List (Op (Fin 7))) (e : E) : E := os.foldl (fun e o => opAct o e) e

lemma oprop_cons (o : Op (Fin 7)) (os : List (Op (Fin 7))) (e : E) :
    oprop (o :: os) e = oprop os (opAct o e) := rfl

lemma opAct_add (o : Op (Fin 7)) (e e' : E) : opAct o (e + e') = opAct o e + opAct o e' := by
  cases o <;> simp only [opAct, act_add]

lemma oprop_add : ∀ (os : List (Op (Fin 7))) (e e' : E), oprop os (e + e') = oprop os e + oprop os e'
  | [], _, _ => rfl
  | o :: os, e, e' => by rw [oprop_cons, oprop_cons, oprop_cons, opAct_add, oprop_add os]

/-! ## 3. Finite checks on the encoder -/

/-- the generator of sector `b` (`true` = Z) on block `q`, propagated through the encoder -/
def genO (kind2 : Bool) (q : Fin 7) (b : Bool) : E :=
  oprop (midOps kind2) (fun s i => if s = b then e1 q i else 0)

/-- **The renamed raw |0>_L circuit prepares |0>_L of `Pattern.Steane.code`.** The X_L of the
three |+> data blocks `0, 1, 3` propagate to three independent elements of `Stb` (X-type, no Z
part), the Z_L of the four |0> blocks `2, 4, 5, 6` to four independent elements of `Nrm`
(Z-type, no X part); so the output's X stabilizers are `Stb` and its Z stabilizers `Nrm`. -/
theorem zero2_ideal :
    let g := fun q b => genO false q b
    (g 0 false true = 0 ∧ g 1 false true = 0 ∧ g 3 false true = 0) ∧
    (stbB (g 0 false false) ∧ stbB (g 1 false false) ∧ stbB (g 3 false false)) ∧
    (∀ a b c : ZMod 2, (a, b, c) ≠ (0, 0, 0) →
      (fun i => a * g 0 false false i + b * g 1 false false i + c * g 3 false false i) ≠ 0) ∧
    (g 2 true false = 0 ∧ g 4 true false = 0 ∧ g 5 true false = 0 ∧ g 6 true false = 0) ∧
    (nrmB (g 2 true true) ∧ nrmB (g 4 true true) ∧ nrmB (g 5 true true) ∧
      nrmB (g 6 true true)) ∧
    (∀ a b c d : ZMod 2, (a, b, c, d) ≠ (0, 0, 0, 0) →
      (fun i => a * g 2 true true i + b * g 4 true true i + c * g 5 true true i +
        d * g 6 true true i) ≠ 0) := by
  decide +kernel

/-- **The renamed raw |+>_L circuit prepares |+>_L of `Pattern.Steane.code`** (mirror). -/
theorem plus2_ideal :
    let g := fun q b => genO true q b
    (g 0 true false = 0 ∧ g 1 true false = 0 ∧ g 3 true false = 0) ∧
    (stbB (g 0 true true) ∧ stbB (g 1 true true) ∧ stbB (g 3 true true)) ∧
    (∀ a b c : ZMod 2, (a, b, c) ≠ (0, 0, 0) →
      (fun i => a * g 0 true true i + b * g 1 true true i + c * g 3 true true i) ≠ 0) ∧
    (g 2 false true = 0 ∧ g 4 false true = 0 ∧ g 5 false true = 0 ∧ g 6 false true = 0) ∧
    (nrmB (g 2 false false) ∧ nrmB (g 4 false false) ∧ nrmB (g 5 false false) ∧
      nrmB (g 6 false false)) ∧
    (∀ a b c d : ZMod 2, (a, b, c, d) ≠ (0, 0, 0, 0) →
      (fun i => a * g 2 false false i + b * g 4 false false i + c * g 5 false false i +
        d * g 6 false false i) ≠ 0) := by
  decide +kernel

/-- a sector-`s` vector placed in sector `s` -/
def inS (s : Bool) (v : Fin 7 → ZMod 2) : E := fun s' i => if s' = s then v i else 0

/-- **Gauge (finite check).** Logical values of sector `s` sitting on the data blocks whose inner
ancilla is NOT stabilizer-type in sector `s` (|+> in X, |0> in Z: the logical operator acts
trivially on the inner state) are mapped by the encoder into the outer trivial group of the
prepared outer state in sector `s` (`triv kind2 s`: `Stb` if stabilizer-type, else `Nrm`). -/
theorem gauge_vec : ∀ (kind2 s : Bool) (a0 a1 a2 a3 a4 a5 a6 : ZMod 2),
    (∀ i : Fin 7, dataKind kind2 i = s → (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) i = 0) →
    trivB kind2 s (oprop (midOps kind2) (inS s ![a0, a1, a2, a3, a4, a5, a6]) s) = true := by
  decide +kernel

/-- the encoder does not mix the sectors -/
theorem nomix_vec : ∀ (kind2 s : Bool) (a0 a1 a2 a3 a4 a5 a6 : ZMod 2),
    oprop (midOps kind2) (inS s ![a0, a1, a2, a3, a4, a5, a6]) (!s) = 0 := by
  decide +kernel

/-- the gauge statement for every vector -/
theorem gauge (kind2 s : Bool) (e : E) (he : ∀ i, dataKind kind2 i = s → e s i = 0) :
    oprop (midOps kind2) e s ∈ triv kind2 s := by
  have hsplit : e = inS s (e s) + inS (!s) (e (!s)) := by
    funext s' i
    cases s <;> cases s' <;> simp [inS]
  have h1 : oprop (midOps kind2) (inS s (e s)) s ∈ triv kind2 s := by
    have hv := vec_eta (e s)
    rw [hv]
    refine (trivB_iff _ _ _).mp (gauge_vec kind2 s _ _ _ _ _ _ _ fun i hi => ?_)
    rw [← hv]; exact he i hi
  have h2 : oprop (midOps kind2) (inS (!s) (e (!s))) s = 0 := by
    have hv := vec_eta (e (!s))
    rw [hv]
    have := nomix_vec kind2 (!s) (e (!s) 0) (e (!s) 1) (e (!s) 2) (e (!s) 3) (e (!s) 4)
      (e (!s) 5) (e (!s) 6)
    rwa [Bool.not_not] at this
  rw [hsplit, oprop_add, Pi.add_apply, h2, add_zero]
  exact h1

/-! ## 4. The static cones of the leaf events (shapes) -/

/-- the kind of the inner ancilla read by op `k` of the leaf program (`new`: the data kind;
ECa: |+>; ECb: |0>) -/
def opKind (kind2 : Bool) : Option (Op (Fin 7)) → Bool
  | some (.new b) => dataKind kind2 b
  | some (.ec s _) => !s
  | _ => false

/-- (number of location classes, number of |+> readings, number of |0> readings) of the cone of
event `k` of the leaf program -/
def shapeL (kind2 : Bool) (k : ℕ) : ℕ × ℕ × ℕ :=
  ((ecOf (leafProg kind2) k).cls.toFinset.card,
   ((ecOf (leafProg kind2) k).slots.filter fun q => opKind kind2 (leafProg kind2)[q.1]?).length,
   ((ecOf (leafProg kind2) k).slots.filter fun q => !opKind kind2 (leafProg kind2)[q.1]?).length)

/-- **The shapes of the leaf events** (RAW and LAST of `steane_inst.py`, renamed by `τ`):
first round, sector X, blocks 0..6; first round, sector Z; second round. The cones have no
outer-reading part, every reading of the cone of a sector-`s` event is read in sector `s`, and
no reading occurs twice. -/
theorem leaf_shapes :
    (blocks.map fun b => shapeL false (r1 false b)) =
      [(6, 2, 0), (6, 2, 0), (10, 3, 1), (6, 2, 0), (11, 3, 1), (9, 3, 1), (12, 4, 1)] ∧
    (blocks.map fun b => shapeL false (r1 true b)) =
      [(13, 2, 4), (13, 2, 4), (7, 1, 2), (13, 2, 4), (7, 1, 2), (7, 1, 2), (7, 1, 2)] ∧
    (blocks.map fun b => shapeL true (r1 false b)) =
      [(12, 4, 1), (12, 4, 1), (6, 2, 0), (12, 4, 1), (6, 2, 0), (6, 2, 0), (6, 2, 0)] ∧
    (blocks.map fun b => shapeL true (r1 true b)) =
      [(7, 1, 2), (7, 1, 2), (11, 2, 3), (7, 1, 2), (12, 2, 3), (10, 2, 3), (13, 2, 4)] ∧
    (∀ kind2 : Bool, ∀ b : Fin 7, shapeL kind2 (r2 false b) = (5, 2, 1) ∧
      shapeL kind2 (r2 true b) = (5, 1, 2)) := by
  decide +kernel

theorem leaf_cone_simple : ∀ (kind2 s : Bool) (b : Fin 7) (r : Bool),
    let K := ecOf (leafProg kind2) (if r then r2 s b else r1 s b)
    K.k2 = [] ∧ K.slots.Nodup ∧ K.cls.Nodup ∧ ∀ q ∈ K.slots, q.2 = s := by
  decide +kernel

/-- the latest-step cone of block `b`, sector `s`, at the end of the leaf: X: the second-round
ECa (gate, measurement) and the ECb gate, readings (ECa, X) and (ECb, X); Z: the second-round
ECb, reading (ECb, Z) -/
theorem leaf_last : ∀ (kind2 : Bool) (b : Fin 7),
    cones (leafProg kind2) 54 b false =
      ⟨[(r2 false b, false), (r2 false b, true), (r2 true b, false)],
        [(r2 false b, false), (r2 true b, false)], []⟩ ∧
    cones (leafProg kind2) 54 b true =
      ⟨[(r2 true b, false), (r2 true b, true)], [(r2 true b, true)], []⟩ := by
  decide +kernel

end FactoryOuter

#print axioms FactoryOuter.zero2_ideal
#print axioms FactoryOuter.plus2_ideal
#print axioms FactoryOuter.gauge
#print axioms FactoryOuter.leaf_shapes
#print axioms FactoryOuter.leaf_last

end FTQC
