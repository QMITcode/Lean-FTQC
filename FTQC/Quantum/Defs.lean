/-
# Quantum semantics of tick-level CSS circuits under stochastic local noise

This file is the specification of the end-to-end theorems: it contains definitions only, and
`FaultTolerant` at the end is the statement that the instances prove. Note that the statement
says nothing without the decoder: a constant decoder satisfies it for every valid circuit; the
content of an instance is in its decoder (see `Bell1Meaning.lean`).

**Circuits.** A circuit on `n` qubits is a list of ticks; a tick is a list of operations on
disjoint qubits: `prepZ` (|0⟩), `prepX` (|+⟩), `cx c t`, `measZ`, `measX`. Every live qubit that a
tick does not touch idles (`Circuit.locs` inserts the idles). Every qubit is prepared once,
before anything else acts on it, and measured once, after which nothing acts on it
(`Circuit.Valid`, a decidable condition). The fault locations are the entries of `locs`.

**States.** The system has the computational basis `Pat n = Fin n → ZMod 2`; an environment is any
finite type `E`. A joint (unnormalized) vector is `Pat n → E → ℂ`.

**Ideal operations.** Fresh qubits start in |0⟩, so `prepZ` and `idle` act as the identity and
`prepX` as a Hadamard; `cx` permutes basis states; a measurement in the X basis is a Hadamard
followed by a measurement in the computational basis. Since nothing acts on a measured qubit
afterwards, every computational-basis measurement is deferred to the end of the circuit
(the deferred-measurement principle, here a matter of definition: no later operation touches
the qubit, so measuring then or at the end gives the same joint record distribution). The record
`r : Pat n` is the final computational-basis outcome of all qubits.

**Noise (stochastic local quantum noise).** A random set `F` of faulty locations is drawn from a
law `P`. Given `F`, each faulty location applies, after its ideal operation, an arbitrary
isometry `adv F ℓ` of (its qubits) ⊗ (environment); the operation may depend on all of `F`, and
the environment, prepared in a state `env0 F`, carries arbitrary correlations between faulty
locations and over time. Faults act after their location's operation; this loses nothing,
because a fault before an operation is a fault after the previous operation on the same qubits
(every live qubit has a location in every tick, idles included). Isometries on a finite
environment realize every CPTP map by Stinespring dilation (not formalized here). Pauli faults, depolarizing faults, coherent faults at faulty locations
and leakage into the environment are special cases. The only hypothesis on `P` used by the
theorems is the local-stochastic condition `CoverAlgebra.LS`: `Pr[G ⊆ F] ≤ ∏_{ℓ ∈ G} w ℓ`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra

namespace FTQC

namespace Q

open Finset

/-! ## Basis patterns -/

/-- computational-basis patterns (also Pauli X- and Z-parts) on `n` qubits -/
abbrev Pat (n : ℕ) := Fin n → ZMod 2

/-- the dot product of two patterns -/
def dot {n : ℕ} (u v : Pat n) : ZMod 2 := ∑ i, u i * v i

/-- `(-1)^b` for a bit `b` -/
def sgn (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- the unit vector at qubit `q` -/
def single {n : ℕ} (q : Fin n) : Pat n := Pi.single q 1

/-- the patterns supported in `A` -/
def supported {n : ℕ} (A : Finset (Fin n)) : Finset (Pat n) :=
  univ.filter fun a => ∀ i, i ∉ A → a i = 0

/-- the restriction of `x` to `A`, extended by zero -/
def proj {n : ℕ} (A : Finset (Fin n)) (x : Pat n) : Pat n := fun i => if i ∈ A then x i else 0

/-! ## Circuits -/

/-- the operations of a tick-level CSS circuit -/
inductive Op (n : ℕ) where
  | prepZ (q : Fin n)
  | prepX (q : Fin n)
  | cx (c t : Fin n)
  | idle (q : Fin n)
  | measZ (q : Fin n)
  | measX (q : Fin n)
  deriving DecidableEq, Repr

namespace Op
variable {n : ℕ}

/-- the qubits an operation acts on -/
def qubits : Op n → List (Fin n)
  | prepZ q => [q] | prepX q => [q] | cx c t => [c, t] | idle q => [q]
  | measZ q => [q] | measX q => [q]

def isPrep : Op n → Bool
  | prepZ _ => true | prepX _ => true | _ => false

def isMeas : Op n → Bool
  | measZ _ => true | measX _ => true | _ => false

end Op

/-- a circuit: a list of ticks -/
structure Circuit (n : ℕ) where
  ticks : List (List (Op n))

namespace Circuit
variable {n : ℕ}

/-- qubits touched by a tick -/
def touched (tk : List (Op n)) : List (Fin n) := tk.flatMap Op.qubits

/-- qubits prepared in the ticks before tick `k` -/
def preppedBefore (C : Circuit n) (k : ℕ) : List (Fin n) :=
  ((C.ticks.take k).flatten.filter Op.isPrep).flatMap Op.qubits

/-- qubits measured in the ticks before tick `k` -/
def measuredBefore (C : Circuit n) (k : ℕ) : List (Fin n) :=
  ((C.ticks.take k).flatten.filter Op.isMeas).flatMap Op.qubits

/-- the idles of tick `k`: live qubits (prepared before, not yet measured) not touched by it -/
def idles (C : Circuit n) (k : ℕ) (tk : List (Op n)) : List (Op n) :=
  ((List.finRange n).filter fun q =>
      q ∈ C.preppedBefore k ∧ q ∉ C.measuredBefore k ∧ q ∉ touched tk).map Op.idle

/-- **the fault locations**, in time order: each tick's operations, then its idles -/
def locs (C : Circuit n) : List (Op n) :=
  (C.ticks.zipIdx.map fun (tk, k) => tk ++ C.idles k tk).flatten

/-- the conditions under which the semantics below is the physical one: the operations of a
tick act on distinct qubits; every qubit is prepared exactly once, in a tick before any other
operation on it; every qubit is measured exactly once; nothing acts on a measured qubit later -/
def Valid (C : Circuit n) : Prop :=
  (∀ tk ∈ C.ticks, (touched tk).Nodup) ∧
  ((C.ticks.flatten.filter Op.isPrep).flatMap Op.qubits).Perm (List.finRange n) ∧
  ((C.ticks.flatten.filter Op.isMeas).flatMap Op.qubits).Perm (List.finRange n) ∧
  (∀ p ∈ C.ticks.zipIdx, ∀ op ∈ p.1, ∀ q ∈ op.qubits,
      (op.isPrep = false → q ∈ C.preppedBefore p.2) ∧ q ∉ C.measuredBefore p.2)

end Circuit

/-! ## States and ideal operations -/

/-- joint vectors of system and environment -/
abbrev Vec (n : ℕ) (E : Type*) := Pat n → E → ℂ

/-- squared norm -/
noncomputable def nsq {n : ℕ} {E : Type*} [Fintype E] (ψ : Vec n E) : ℝ :=
  ∑ x, ∑ e, ‖ψ x e‖ ^ 2

/-- the controlled-NOT on basis patterns -/
def cxmap {n : ℕ} (c t : Fin n) (x : Pat n) : Pat n := x + x c • single t

/-- the Hadamard gate on qubit `q` -/
noncomputable def hadamard {n : ℕ} {E : Type*} (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => (1 / Real.sqrt 2 : ℂ) *
    (ψ (Function.update x q 0) e + sgn (x q) * ψ (Function.update x q 1) e)

/-- the ideal action of an operation (preparations act on fresh |0⟩; measurements are deferred) -/
noncomputable def Op.act {n : ℕ} {E : Type*} : Op n → Vec n E → Vec n E
  | .prepZ _ => id
  | .prepX q => hadamard q
  | .cx c t => fun ψ x e => ψ (cxmap c t x) e
  | .idle _ => id
  | .measZ _ => id
  | .measX q => hadamard q

/-- an operator on the qubits `A` and the environment, the identity on the other qubits, given by
its kernel `κ`: `(K ψ)(x, e) = ∑_{a, e'} κ (x|_A) a e e' ψ (x with x|_A replaced by a, e')`.
Every linear operator on (qubits of `A`) ⊗ (environment) has this form. -/
structure LocalOp (n : ℕ) (E : Type*) where
  A : Finset (Fin n)
  κ : Pat n → Pat n → E → E → ℂ

noncomputable def LocalOp.act {n : ℕ} {E : Type*} [Fintype E] (K : LocalOp n E) (ψ : Vec n E) :
    Vec n E :=
  fun x e => ∑ a ∈ supported K.A, ∑ e', K.κ (proj K.A x) a e e' * ψ (x - proj K.A x + a) e'

/-- an isometry (on a finite-dimensional space: a unitary) -/
def LocalOp.Isometric {n : ℕ} {E : Type*} [Fintype E] (K : LocalOp n E) : Prop :=
  ∀ ψ : Vec n E, nsq (K.act ψ) = nsq ψ

/-! ## Noisy runs -/

/-- the locations of a circuit -/
abbrev Loc {n : ℕ} (C : Circuit n) := Fin C.locs.length

/-- an adversary: for every fault set and faulty location, the operator applied there -/
abbrev Adversary {n : ℕ} (C : Circuit n) (E : Type*) := Finset (Loc C) → Loc C → LocalOp n E

/-- an admissible adversary: at a faulty location it acts on that location's qubits (and the
environment) only, and is an isometry -/
def Adversary.Valid {n : ℕ} {C : Circuit n} {E : Type*} [Fintype E] (adv : Adversary C E) :
    Prop :=
  ∀ F ℓ, (adv F ℓ).A = (C.locs.get ℓ).qubits.toFinset ∧ (adv F ℓ).Isometric

/-- the joint vector after the first `k` locations, with faults `F` -/
noncomputable def runK {n : ℕ} (C : Circuit n) {E : Type*} [Fintype E] (adv : Adversary C E)
    (F : Finset (Loc C)) (ψ0 : Vec n E) : ℕ → Vec n E
  | 0 => ψ0
  | k + 1 =>
    if h : k < C.locs.length then
      let ψ := (C.locs.get ⟨k, h⟩).act (runK C adv F ψ0 k)
      if (⟨k, h⟩ : Loc C) ∈ F then (adv F ⟨k, h⟩).act ψ else ψ
    else runK C adv F ψ0 k

/-- the initial vector: all qubits in |0⟩, the environment in `e0` -/
noncomputable def init {n : ℕ} {E : Type*} (e0 : E → ℂ) : Vec n E :=
  fun x e => (if x = 0 then 1 else 0) * e0 e

/-- the final joint vector with faults `F` -/
noncomputable def final {n : ℕ} (C : Circuit n) {E : Type*} [Fintype E] (adv : Adversary C E)
    (F : Finset (Loc C)) (e0 : E → ℂ) : Vec n E :=
  runK C adv F (init e0) C.locs.length

/-- the Born-rule probability of the record `r` given the fault set `F` -/
noncomputable def recProb {n : ℕ} (C : Circuit n) {E : Type*} [Fintype E] (adv : Adversary C E)
    (F : Finset (Loc C)) (e0 : E → ℂ) (r : Pat n) : ℝ :=
  ∑ e, ‖final C adv F e0 r e‖ ^ 2

/-- **the probability that the decoded output differs from `ans`**, under the fault law `P`,
the adversary `adv` and the environment states `env0` -/
noncomputable def failProb {n : ℕ} (C : Circuit n) {E : Type*} [Fintype E] {O : Type*}
    [DecidableEq O] (P : Finset (Loc C) → ℝ) (adv : Adversary C E)
    (env0 : Finset (Loc C) → E → ℂ) (D : Pat n → O) (ans : O) : ℝ :=
  ∑ F, P F * ∑ r, if D r ≠ ans then recProb C adv F (env0 F) r else 0

/-- the noise hypothesis of every theorem: a nonnegative law that is local-stochastic with
weight `p` at every location -/
def NoiseLS {n : ℕ} (C : Circuit n) (P : Finset (Loc C) → ℝ) (p : ℝ) : Prop :=
  (∀ F, 0 ≤ P F) ∧ CoverAlgebra.LS P (fun _ => p)

/-- normalized environment states -/
def EnvNormalized {n : ℕ} {C : Circuit n} {E : Type*} [Fintype E]
    (env0 : Finset (Loc C) → E → ℂ) : Prop :=
  ∀ F, ∑ e, ‖env0 F e‖ ^ 2 = 1

/-- **The end-to-end fault-tolerance statement** for a circuit `C`, a decoder `D` with the
answer `ans`, and a bound `U : ℝ → ℝ` on the failure probability as a function of the
per-location weight `p`: for every finite environment, normalized environment state,
admissible adversary and local-stochastic law of weight `p`, the probability that the decoded
record differs from `ans` is at most `U p`. -/
def FaultTolerant {n : ℕ} (C : Circuit n) {O : Type*} [DecidableEq O] (D : Pat n → O) (ans : O)
    (U : ℝ → ℝ) : Prop :=
  C.Valid ∧
  ∀ (E : Type) [Fintype E] [DecidableEq E] (env0 : Finset (Loc C) → E → ℂ)
    (adv : Adversary C E) (P : Finset (Loc C) → ℝ) (p : ℝ),
    0 ≤ p → EnvNormalized env0 → adv.Valid → NoiseLS C P p →
    failProb C P adv env0 D ans ≤ U p

end Q

end FTQC
