/-
Stage 9, part 4: the model on concrete programs.

(A) One-level Steane, `NEW zero Q; ECa; ECb; output Q` (with Flow's idle of a fresh block in its
own tick): the cones of the four decoding events, their location counts per coordinate and
their readings, computed by `decide`, equal to `cones.Flow` (run on tf.local, see REPORT9):
ECa X: 3 classes, readings (zero,X), (plus,X); ECb Z: 4, (zero,Z), (plus,Z), (zero,Z);
out X: 3, (plus,X), (zero,X); out Z: 2, (zero,Z).
A concrete model of it (Steane code, inputs zero, adversary flipping every touched bit) has a
VALID split, two measurement faults at different coordinates of ECa make that event fail
(`Fail` is not empty), one fault does not; so the hypotheses of T1 are satisfiable and its
conclusion is not vacuous.

(B) Two-level Steane, `closure-two-level-steane.json`: the inner cones of all eight inner
events (location counts per coordinate at every column and coordinate, readings by kind and
sector) and the four outer cones, computed by `decide`, are exactly those of `cones.Flow` and of
`PROGRAM`/`OUTER` in `steane_inst.py` (stage 8); the static condition `WF` holds; the gauge
cones of the output are `[(0,X), (5,X)]` and `[(0,Z), (4,Z)]`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Cover.Substitution
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Pattern

namespace ConeDemo

open ConeSem

/-! ## (A) One level -/

/-- `k mod n` as an element of `Fin n` -/
def fmod (n : ℕ) [NeZero n] (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- `NEW zero Q` (op 0), the idle of `Q` in that tick (op 1), `ECa` (op 2), `ECb` (op 3),
`out X` (op 4), `out Z` (op 5) -/
def prog1 : List (Op Unit) :=
  [.new (), .idle (), .ec false (), .ec true (), .out false (), .out true ()]

/-- the inner cones of the four events, symbolic -/
theorem cones1 :
    ecOf prog1 2 = ⟨[(1, false), (2, false), (2, true)], [(0, false), (2, false)], []⟩ ∧
    ecOf prog1 3 = ⟨[(1, false), (2, false), (3, false), (3, true)],
      [(0, true), (2, true), (3, true)], []⟩ ∧
    ecOf prog1 4 = ⟨[(2, false), (2, true), (3, false)], [(2, false), (3, false)], []⟩ ∧
    ecOf prog1 5 = ⟨[(3, false), (3, true)], [(3, true)], []⟩ := by
  decide

/-- physical locations of the one-level example: (op, role, coordinate) -/
abbrev S1 := Fin 6 × Bool × Fin 7

/-- the outer code of a single-level program (`Cc = Unit`): trivial -/
def code2U : Code Unit :=
  trivialCode Unit (fun _ => 1) (Pi.evalAddMonoidHom (fun _ : Unit => ZMod 2) ()) rfl

/-- A concrete one-level model: Steane code in both sectors, inputs zero, no junk, every
faulty location flips every bit it touches. Readings are numbered by the op consuming them
(`0` = the |0> of `NEW`, `2` = the |+> of ECa, `3` = the |0> of ECb). -/
def M1 : Model S1 (Fin 7) Unit (Fin 6) Unit where
  code := fun _ => Steane.code
  code2 := fun _ => code2U
  prog := prog1
  loc := fun κ _ i => (fmod 6 κ.1, κ.2, i)
  rd := fun k _ => fmod 6 k
  K2loc := fun _ _ _ => ∅
  K2anc := fun _ _ => []
  J1 := fun _ => ∅
  D1 := fun _ _ => ∅
  stb1 := fun r => if r.1 = 2 then r.2 else !r.2
  J2 := fun _ => ∅
  D2 := fun _ _ => ∅
  stb2 := fun _ => true
  adv := fun _ _ _ _ => 1
  inp1 := fun _ _ => 0
  inp2 := fun _ _ _ => 0

/-- the zero split -/
def Q0 : Split S1 (Fin 7) Unit (Fin 6) := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩

/-- location counts per coordinate of the four events (Flow: 3, 4, 3, 2) and their readings
(as (reading, sector)) -/
theorem counts1 : (∀ i, (M1.Lc (ecOf prog1 2) () i).card = 3) ∧
    (∀ i, (M1.Lc (ecOf prog1 3) () i).card = 4) ∧
    (∀ i, (M1.Lc (ecOf prog1 4) () i).card = 3) ∧
    (∀ i, (M1.Lc (ecOf prog1 5) () i).card = 2) ∧
    M1.Ac (ecOf prog1 2) () = [(0, false), (2, false)] ∧
    M1.Ac (ecOf prog1 3) () = [(0, true), (2, true), (3, true)] ∧
    M1.Ac (ecOf prog1 4) () = [(2, false), (3, false)] ∧
    M1.Ac (ecOf prog1 5) () = [(3, true)] := by
  decide

lemma code2U_L (v : Unit → ZMod 2) : code2U.L v = v () := rfl

/-- the zero split is valid for `M1`: the hypotheses of T1-T3 are satisfiable -/
theorem valid1 : M1.Valid Q0 where
  c1_nrm := fun r F _ => by
    simp only [Model.aC, M1, Q0, add_zero]; exact AddSubgroup.zero_mem _
  c1_stb := fun r F _ _ => by
    simp only [Model.aC, M1, Q0, add_zero]; exact AddSubgroup.zero_mem _
  c1_dirt := fun r F i _ h => by simp [Q0] at h
  c2_nrm := fun q c F _ => by
    simp only [Model.oC, M1, Q0, add_zero]; exact AddSubgroup.zero_mem _
  c2_dirt := fun q c F i _ h => by simp [Q0] at h
  o_nrm := fun q F _ => AddSubgroup.mem_top _
  o_stb := fun q F _ _ => by
    show _ ∈ (Pi.evalAddMonoidHom (fun _ : Unit => ZMod 2) ()).ker
    rw [AddMonoidHom.mem_ker]
    simp [Model.yC, Model.Yv, Model.oC, M1, Q0]
  o_dirt := fun q F c _ h => by simp [Q0] at h

/-- the static condition `WF` of the outer level FAILS for `M1`: its `new` consumes a |0>
whose Z-sector contract is only normalizer-type (Z_L acts trivially on |0>_L). This is why
the outer theorems exclude inner `new` blocks in practice (REPORT9, F2); T1 and T2 do not need
`WF`. -/
theorem not_wf1 : ¬ M1.WF := fun h => by
  have := h.new_stb 0 () rfl () true
  revert this; decide

/-- two measurement faults of ECa, at coordinates 0 and 1 -/
def F2 : Finset S1 := {(2, true, 0), (2, true, 1)}
/-- one measurement fault of ECa -/
def F1 : Finset S1 := {(2, true, 0)}

/-- two faults at different coordinates of the cone make the ECa event fail ... -/
theorem fail_two : F2 ∈ M1.Fail Q0 2 () := by
  rw [Model.mem_Fail]; decide +kernel

/-- ... one fault does not -/
theorem nofail_one : F1 ∉ M1.Fail Q0 2 () := by
  rw [Model.mem_Fail, not_not]; decide +kernel

/-- T1 on this event: the failure is explained by two dirty coordinates of its cone -/
example : (∃ a ∈ M1.Ac (ecOf M1.prog 2) (), F2 ∈ M1.J1 a) ∨
    (M1.code (secAt M1.prog 2)).t <
      (Closure.dirtSet (M1.Lc (ecOf M1.prog 2) ()) (M1.Ac (ecOf M1.prog 2) ()) M1.D1 F2).card :=
  M1.T1 Q0 valid1 2 () F2 fail_two

/-- **Gauge (finding F1).** The same program with the |0> of `NEW` carrying a Z_L (all ones)
in its Z sector, which acts trivially on |0>_L and is allowed by its normalizer-type Z contract.
No fault, no junk, no inner decoder fails, yet the honest decoding of `out Z` (op 5) has
logical value `1`: "logical error zero in both sectors" is false in the sector in which the
ideal output state is a logical eigenstate. In the split this is the outer small part
`L(c) = 1` of the inner `new`, so the outer event of op 5 counts as exceeding (`Exc`); T3 does
not apply because `WF` fails (`not_wf1`). -/
def M1g : Model S1 (Fin 7) Unit (Fin 6) Unit :=
  { M1 with inp1 := fun r _ => if r = (0, true) then (fun _ => 1) else 0 }

theorem valid1g : M1g.Valid Q0 where
  c1_nrm := fun r F _ => by
    simp only [Model.aC, M1g, M1, Q0, add_zero]
    split_ifs
    · exact Steane.mem_Nrm.mpr Steane.ones_syn
    · exact AddSubgroup.zero_mem _
  c1_stb := fun r F _ hs => by
    simp only [Model.aC, M1g, M1, Q0, add_zero]
    split_ifs with h
    · subst h; simp [M1g, M1] at hs
    · exact AddSubgroup.zero_mem _
  c1_dirt := fun r F i _ h => by simp [Q0] at h
  c2_nrm := fun q c F _ => by
    simp only [Model.oC, M1g, M1, Q0, add_zero]; exact AddSubgroup.zero_mem _
  c2_dirt := fun q c F i _ h => by simp [Q0] at h
  o_nrm := fun q F _ => AddSubgroup.mem_top _
  o_stb := fun q F _ _ => by
    show _ ∈ (Pi.evalAddMonoidHom (fun _ : Unit => ZMod 2) ()).ker
    rw [AddMonoidHom.mem_ker]
    simp [Model.yC, Model.Yv, Model.oC, M1g, M1, Q0]
  o_dirt := fun q F c _ h => by simp [Q0] at h

theorem gauge1 : (∀ k : Fin 6, M1g.ftmAt Q0 ∅ k.val () = 0) ∧
    (M1g.code true).lbit (M1g.xe ∅ 5 ()) = 1 ∧ ∅ ∈ M1g.Exc Q0 5 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [Model.mem_Exc]; decide +kernel

/-! ## (B) Two levels: `closure-two-level-steane.json` -/

/-- `NEW zero2 Q` (0), its idle (1), `ECa` (2), `ECb` (3), `EC2a` + X half of `EC2b` (4),
Z half of `EC2b` (5), `ECa` (6), `ECb` (7), `out X` (8), `out Z` (9) -/
def prog2 : List (Op Unit) :=
  [.new2 (), .idle (), .ec false (), .ec true (), .ec2 false (), .ec2 true (),
   .ec false (), .ec true (), .out false (), .out true ()]

/-- inner readings: the ancilla consumed by op `k` at column `c`, or the residual atom `j` of
the outer reading of op `k` at column `c` (Flow's `_post_ec`: `0` = plus X, `1` = zero X,
`2` = zero Z) -/
inductive R2 where
  | slot (k : Fin 10) (c : Fin 7)
  | std (k : Fin 10) (j : Fin 3) (c : Fin 7)
  deriving DecidableEq

/-- kind of an inner reading: `true` = |+>, `false` = |0> -/
def kindR : R2 → Bool
  | .slot k _ => decide (k = 2 ∨ k = 6)
  | .std _ j _ => decide (j = 0)

/-- physical locations: a location class `(op, role)` or one of the four residual location
classes `c1, m1, c2, m2` of an outer reading (Flow's `_post_ec`), at a column and coordinate -/
abbrev S2 := ((Fin 10 × Bool) ⊕ (Fin 10 × Fin 4)) × Fin 7 × Fin 7

def loc2 (κ : ℕ × Bool) (c : Fin 7) (i : Fin 7) : S2 := (.inl (fmod 10 κ.1, κ.2), c, i)
def rd2 (k : ℕ) (c : Fin 7) : R2 := .slot (fmod 10 k) c
def K2loc2 (q : ℕ × Bool) (c : Fin 7) (i : Fin 7) : Finset S2 :=
  if q.2 = false then {(.inr (fmod 10 q.1, 0), c, i), (.inr (fmod 10 q.1, 1), c, i),
      (.inr (fmod 10 q.1, 2), c, i)}
  else {(.inr (fmod 10 q.1, 2), c, i), (.inr (fmod 10 q.1, 3), c, i)}
def K2anc2 (q : ℕ × Bool) (c : Fin 7) : List (R2 × Bool) :=
  if q.2 = false then [(.std (fmod 10 q.1) 0 c, false), (.std (fmod 10 q.1) 1 c, false)]
  else [(.std (fmod 10 q.1) 2 c, true)]

/-- the location sets and readings of a cone, for these data (`Model.Lc`, `Model.Ac` of any
model with these fields, see `Lc_eq`) -/
def Lc2 (K : ICone) (c : Fin 7) (i : Fin 7) : Finset S2 :=
  (K.cls.map (fun κ => loc2 κ c i)).toFinset ∪ K.k2.toFinset.biUnion (fun q => K2loc2 q c i)
def Ac2 (K : ICone) (c : Fin 7) : List (R2 × Bool) :=
  K.slots.map (fun q => (rd2 q.1 c, q.2)) ++ K.k2.flatMap (fun q => K2anc2 q c)

theorem Lc_eq (M : Model S2 (Fin 7) (Fin 7) R2 Unit) (h1 : M.loc = loc2) (h2 : M.K2loc = K2loc2)
    (K : ICone) (c i : Fin 7) : M.Lc K c i = Lc2 K c i := by
  unfold Model.Lc Lc2; rw [h1, h2]
theorem Ac_eq (M : Model S2 (Fin 7) (Fin 7) R2 Unit) (h1 : M.rd = rd2) (h2 : M.K2anc = K2anc2)
    (K : ICone) (c : Fin 7) : M.Ac K c = Ac2 K c := by
  unfold Model.Ac Ac2; rw [h1, h2]

/-- number of readings of kind `kd` (`true` = |+>) in sector `s` -/
def cnt (l : List (R2 × Bool)) (kd s : Bool) : ℕ := (l.filter (fun a => kindR a.1 == kd && a.2 == s)).length

/-- Flow's `weight` of an inner event: `L` locations at every coordinate of every column, and
readings `(|+>,X), (|0>,X), (|+>,Z), (|0>,Z)` counted -/
def shape (k L px zx pz zz : ℕ) : Prop :=
  ∀ c i, (Lc2 (ecOf prog2 k) c i).card = L ∧ cnt (Ac2 (ecOf prog2 k) c) true false = px ∧
    cnt (Ac2 (ecOf prog2 k) c) false false = zx ∧ cnt (Ac2 (ecOf prog2 k) c) true true = pz ∧
    cnt (Ac2 (ecOf prog2 k) c) false true = zz

instance (k L px zx pz zz : ℕ) : Decidable (shape k L px zx pz zz) := by
  unfold shape; infer_instance

/-- **The eight inner events**, as `cones.Flow` and `PROGRAM` of `steane_inst.py`:
`E(6, plusX=2, zeroX=1), E(6, zeroZ=2, plusZ=1), E(8, plusX=2, zeroX=2), E(9, zeroZ=3),
E(10, plusX=3, zeroX=2), E(9, zeroZ=3, plusZ=1), E(3, plusX=1, zeroX=1), E(2, zeroZ=1)` -/
theorem shapes2 :
    shape 2 6 2 1 0 0 ∧ shape 3 6 0 0 1 2 ∧ shape 4 8 2 2 0 0 ∧ shape 5 9 0 0 0 3 ∧
    shape 6 10 3 2 0 0 ∧ shape 7 9 0 0 1 3 ∧ shape 8 3 1 1 0 0 ∧ shape 9 2 0 0 0 1 := by
  decide +kernel

/-- **The four outer events**, as `cones.Flow` and `OUTER` of `steane_inst.py`: X ec2 sees the
inner events of ops 2, 4 (Flow events 0, 2) and the outer readings zero2 (op 0) and plus2
(op 4); Z ec2: events 3, 5 (Flow 1, 3), readings zero2, plus2, zero2; X out: events 4, 6, 8
(Flow 2, 4, 6), readings plus2 (op 4), zero2 (op 5); Z out: events 5, 7, 9 (Flow 3, 5, 7),
reading zero2 (op 5). -/
theorem outer2 :
    oecOf prog2 4 = ⟨[2, 4], [(0, false), (4, false)]⟩ ∧
    oecOf prog2 5 = ⟨[3, 5], [(0, true), (4, true), (5, true)]⟩ ∧
    oecOf prog2 8 = ⟨[4, 6, 8], [(4, false), (5, false)]⟩ ∧
    oecOf prog2 9 = ⟨[5, 7, 9], [(5, true)]⟩ := by
  decide

/-- the gauge cones of the output: X: the zero2 readings of ops 0 and 5 (both X-sector
stabilizer-type); Z: the zero2 reading of op 0 (Z-sector NORMALIZER-type: Z_L acts trivially
on |0>_L) and the plus2 reading of op 4 -/
theorem gauge2 : gcones prog2 8 () false = [(0, false), (5, false)] ∧
    gcones prog2 9 () true = [(0, true), (4, true)] := by
  decide

/-- stabilizer-type contracts of the readings: |0> in X, |+> in Z (inner and outer) -/
def stb1' (r : R2 × Bool) : Bool := if kindR r.1 then r.2 else !r.2

lemma lt_of_getElem? {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hk
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)] at h
  cases h

lemma wf2_new : ∀ k : Fin 10, ∀ b : Unit, prog2[k.val]? ≠ some (.new b) := by decide

lemma wf2_ec : ∀ k : Fin 10, ∀ s0 : Bool, ∀ c : Fin 7, ∀ s : Bool,
    prog2[k.val]? = some (.ec s0 ()) → s ≠ s0 → stb1' (rd2 k.val c, s) = true := by decide

/-- the static condition `WF` for every model of `prog2` with these readings -/
theorem wf2 (M : Model S2 (Fin 7) (Fin 7) R2 Unit) (hp : M.prog = prog2) (hr : M.rd = rd2)
    (hs : M.stb1 = stb1') : M.WF where
  new_stb := fun k b h c s => by
    rw [hp] at h
    have hk : k < 10 := lt_of_getElem? h
    exact absurd h (wf2_new ⟨k, hk⟩ b)
  ec_stb := fun k s0 b h c s hne => by
    rw [hp] at h
    rw [hr, hs]
    have hk : k < 10 := lt_of_getElem? h
    cases b
    exact wf2_ec ⟨k, hk⟩ s0 c s h hne

/-- A concrete two-level model of `prog2`: Steane code at both levels, inputs zero, no junk,
stabilizer-type contracts by kind (|0>, |0>_L: X; |+>, |+>_L: Z). -/
def M2z : Model S2 (Fin 7) (Fin 7) R2 Unit where
  code := fun _ => Steane.code
  code2 := fun _ => Steane.code
  prog := prog2
  loc := loc2
  rd := rd2
  K2loc := K2loc2
  K2anc := K2anc2
  J1 := fun _ => ∅
  D1 := fun _ _ => ∅
  stb1 := stb1'
  J2 := fun _ => ∅
  D2 := fun _ _ => ∅
  stb2 := fun q => if q.1 = 4 then q.2 else !q.2
  adv := fun _ _ _ _ => 1
  inp1 := fun _ _ => 0
  inp2 := fun _ _ _ => 0

def Q2z : Split S2 (Fin 7) (Fin 7) R2 := ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩

theorem yC2z (F : Finset S2) (q : ℕ × Bool) : M2z.yC Q2z F q = 0 := by
  funext c; simp [Model.yC, Model.Yv, Model.oC, M2z, Q2z]

theorem valid2v : M2z.Valid Q2z where
  c1_nrm := fun r F _ => by
    simp only [Model.aC, M2z, Q2z, add_zero]; exact AddSubgroup.zero_mem _
  c1_stb := fun r F _ _ => by
    simp only [Model.aC, M2z, Q2z, add_zero]; exact AddSubgroup.zero_mem _
  c1_dirt := fun r F i _ h => by simp [Q2z] at h
  c2_nrm := fun q c F _ => by
    simp only [Model.oC, M2z, Q2z, add_zero]; exact AddSubgroup.zero_mem _
  c2_dirt := fun q c F i _ h => by simp [Q2z] at h
  o_nrm := fun q F _ => by rw [yC2z]; exact AddSubgroup.zero_mem _
  o_stb := fun q F _ _ => by rw [yC2z]; exact AddSubgroup.zero_mem _
  o_dirt := fun q F c _ h => by simp [Q2z] at h

/-- the hypotheses of T3 (`Valid` and `WF`) are jointly satisfiable for the two-level example -/
theorem valid2 : M2z.Valid Q2z ∧ M2z.WF := ⟨valid2v, wf2 M2z rfl rfl rfl⟩

/-- **The semantic meaning of the closure theorem for the X sector of the example.** For every
model of `prog2` whose two X-sector gauge readings (the zero2 of ops 0 and 5) have
stabilizer-type contracts, every valid split, and every `TwoLevelC` carrying the model's outer
events of ops 4, 5, 8 and delivering those two readings: a fault pattern outside `X.Final`
decodes the output Q in the X sector (inner decoder per column, `L`, outer decoder, `L`) with
logical error `0`; hence under `X.Hyp` and local-stochastic noise the probability of an X
logical error of the output is at most `X.U w`. -/
theorem steane2_out_X (M : Model S2 (Fin 7) (Fin 7) R2 Unit) (Q : Split S2 (Fin 7) (Fin 7) R2)
    (hp : M.prog = prog2) (hQ : M.Valid Q)
    (hs0 : M.stb2 (0, false) = true) (hs5 : M.stb2 (5, false) = true)
    {Q1 ι Ω : Type*} [DecidableEq Q1] [Fintype Ω]
    (X : Columns.TwoLevelC S2 (Fin 7) (Fin 7) ι Q1 (ℕ × Bool) Ω) (oev : Ω → ℕ)
    (hExc : ∀ o, X.Exc o = M.Exc Q (oev o)) (hJ2 : X.J2 = M.J2)
    (h4 : ∃ o, oev o = 4) (h5 : ∃ o, oev o = 5) (h8 : ∃ o, oev o = 8)
    (hd0 : ((0, false) : ℕ × Bool) ∈ X.del2) (hd5 : ((5, false) : ℕ × Bool) ∈ X.del2) :
    (∀ F, F ∉ X.Final → (M.code2 false).lbit (M.ye F 8) = 0) ∧
    ∀ (w : S2 → ℝ), X.Hyp w → ∀ {P : Finset S2 → ℝ}, (∀ F, 0 ≤ P F) → CoverAlgebra.LS P w →
      CoverAlgebra.Pr P (univ.filter (fun F => (M.code2 false).lbit (M.ye F 8) ≠ 0)) ≤ X.U w := by
  refine M.out_closure Q hQ X oev hExc hJ2 8 false () (Or.inl (by rw [hp]; rfl)) ?_ h8 ?_
  · intro k' hk' s' b' h
    rw [hp] at h
    interval_cases k' <;> simp [prog2] at h <;> assumption
  · rw [hp, gauge2.1]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨hs0, hd0⟩
    · exact ⟨hs5, hd5⟩

end ConeDemo

#print axioms ConeDemo.shapes2
#print axioms ConeDemo.outer2
#print axioms ConeDemo.valid1
#print axioms ConeDemo.not_wf1
#print axioms ConeDemo.fail_two
#print axioms ConeDemo.nofail_one
#print axioms ConeDemo.wf2
#print axioms ConeDemo.valid1g
#print axioms ConeDemo.gauge1
#print axioms ConeDemo.valid2
#print axioms ConeDemo.steane2_out_X

end FTQC
