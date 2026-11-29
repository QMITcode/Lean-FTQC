/-
Stage 11A, part 4: the honest semantics of an outer purification tree, its inner decoding
events and regions (`OConeR`), and the soundness of its `blkT` events (the outer filter rule,
the other-sector rule and the acceptance rule of `GoodCR`).

* `blk2 t p = (honest, frame)`: the honest pattern of every column and sector of the block
  delivered by the subtree `t` at position `p`, and the frame of the bookkeeping split. A leaf is
  the raw preparation (`leafM`, 54 ops); a node runs its check step (`stepM`) on attempts
  `0, 1, …` (fresh inputs per attempt, at positions `(false, k) :: p`, `(true, k) :: p`) and
  delivers the survivor of the first ACCEPTED attempt (attempt `K - 1` if none is).
* Acceptance (a modelling decision; BootLoops never builds this circuit, CIRCUIT_NOTES 6.10):
  attempt `k` is accepted iff the 7 honestly decoded bits of the partner's measurement
  (`ye F 3`: inner decoder per column, then the inner logical value) lie in the outer trivial
  group of the checked sector (`triv kind2 x`: `Stb` if stabilizer-type, else `Nrm`).
* `stat t p`: the latest-step cone of the delivered block (per column, sector, coordinate): for
  a leaf the second-round ECs, for a node the union over ALL attempts of the survivor's ECa and
  ECb (which attempt is delivered depends on `F`).
* Events (`OEv`) with `Loc1`, `anc1` from the stage-9 cones and bad event
  `evO e = coneBad J1f D1f (Loc1 e) (anc1 e) 1`.
* `ocT t`: leaf junk events = the first-round EC events of the sector (RAW), old dirt none, last
  dirt at `c` = the second-round event of the sector at block `c` (LAST); partner dirt at `c` =
  the measurement event at `c`; fresh dirt of sector `s` at `c` = the survivor's correction of
  sector `s` at `c`; rejecting events = the measurement events of all columns; `R p k` = the
  SEMANTIC rejection of attempt `k`.
* `sound`: at every node and leaf, outside `(blkT ..).1 s`, the vector of the logical values of
  the frames of sector `s` is `d + g` with `g` in the outer trivial group and `d` supported on
  the old and last dirt; and (unconditionally) the inner contract `C2ok` of the delivered block
  w.r.t. `stat`.
* `accept_rule`: the acceptance-rule field of `GoodCR`.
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
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerGood
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf
import FTQC.Factory.FactoryOuterModel
import FTQC.Factory.FactoryOuterStep

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

abbrev T2T := TTreeG (Fin 7)

/-! ## 1. Positions in a `TTreeG` -/

def childG (d : Bool) (k : ℕ) : T2T → Option T2T
  | .leaf _ _ => none
  | .node _ np l r => if k < np.K then some (if d then r else l) else none

def subAtRG : T2T → List (Bool × ℕ) → Option T2T
  | t, [] => some t
  | t, (d, k) :: q => (childG d k t).bind fun t' => subAtRG t' q

lemma subAtRG_append : ∀ (q : List (Bool × ℕ)) (t : T2T) (d : Bool) (k : ℕ),
    subAtRG t (q ++ [(d, k)]) = (subAtRG t q).bind (childG d k)
  | [], t, d, k => by simp [subAtRG]
  | (d', k') :: q, t, d, k => by
    simp only [List.cons_append, subAtRG]
    rw [Option.bind_assoc]
    congr 1
    funext t'
    exact subAtRG_append q t' d k

/-- the subtree at a position (positions are read from the instance up to the root) -/
def subAtG (t : T2T) (p : TPos) : Option T2T := subAtRG t p.reverse

lemma subAtG_child {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos} {k : ℕ}
    (h : subAtG t p = some (.node x np l r)) (hk : k < np.K) (d : Bool) :
    subAtG t ((d, k) :: p) = some (if d then r else l) := by
  unfold subAtG at *
  rw [List.reverse_cons, subAtRG_append, h]
  simp [childG, hk]

/-- every node has at least one attempt and a `w_min` not above the minimum weight of the outer
trivial group of its sector -/
def OK2 (kind2 : Bool) : T2T → Prop
  | .leaf _ _ => True
  | .node x np l r => 0 < np.K ∧ np.wmin ≤ wminOf kind2 x ∧ OK2 kind2 l ∧ OK2 kind2 r

lemma firstAcc_lt {P : ℕ → Prop} {K : ℕ} (hK : 0 < K) : firstAcc P K < K := by
  classical
  unfold firstAcc
  split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

/-! ## 2. Static data and honest semantics of the tree -/

/-- **The latest-step cone** of the block delivered by `t` at `p` (column, sector, coordinate):
leaf: the cone of the block at the end of the raw preparation (second-round ECs); node: the
union over all attempts of the cone of the survivor at the end of the step (its ECa, ECb). -/
noncomputable def stat : T2T → TPos → Stat S
  | .leaf _ _, p => (fun c s i => (X.leafM p).Lc (cones (leafProg X.kind2) 54 c s) () i,
      fun c s => (X.leafM p).Ac (cones (leafProg X.kind2) 54 c s) ())
  | .node x np l r, p =>
      (fun c s i => (range np.K).biUnion fun k =>
        (X.stepM x p k (stat l ((false, k) :: p)) (stat r ((true, k) :: p)) 0 0).Lc
          (cones (stepProg x) 6 false s) c i,
       fun c s => (List.range np.K).flatMap fun k =>
        (X.stepM x p k (stat l ((false, k) :: p)) (stat r ((true, k) :: p)) 0 0).Ac
          (cones (stepProg x) 6 false s) c)

/-- **The honest semantics of the tree**: (honest pattern, frame) of the delivered block. -/
noncomputable def blk2 : T2T → TPos → Hon S × Hon S
  | .leaf _ _, p => (fun F c s => (X.leafM p).run F 54 c s (),
      fun F c s => ((X.leafM p).split X.leafQ F 54).fr c s ())
  | .node x np l r, p =>
      let A := fun k => blk2 l ((false, k) :: p)
      let B := fun k => blk2 r ((true, k) :: p)
      let M := fun k => X.stepM x p k (X.stat l ((false, k) :: p)) (X.stat r ((true, k) :: p))
        (A k).1 (B k).1
      let Q := fun k => X.stepQ (A k).1 (A k).2 (B k).1 (B k).2
      let k0 := fun F => firstAcc (fun k => (M k).ye F 3 ∈ triv X.kind2 x) np.K
      (fun F c s => (M (k0 F)).run F 6 false s c,
       fun F c s => ((M (k0 F)).split (Q (k0 F)) F 6).fr false s c)

/-- the step model of attempt `k` of the node `(x, l, r)` at `p` -/
noncomputable def stepAt (x : Bool) (l r : T2T) (p : TPos) (k : ℕ) :
    Model S (Fin 7) (Fin 7) ORd Bool :=
  X.stepM x p k (X.stat l ((false, k) :: p)) (X.stat r ((true, k) :: p))
    (X.blk2 l ((false, k) :: p)).1 (X.blk2 r ((true, k) :: p)).1

/-- its split -/
noncomputable def qAt (l r : T2T) (p : TPos) (k : ℕ) : Split S (Fin 7) (Fin 7) ORd :=
  X.stepQ (X.blk2 l ((false, k) :: p)).1 (X.blk2 l ((false, k) :: p)).2
    (X.blk2 r ((true, k) :: p)).1 (X.blk2 r ((true, k) :: p)).2

/-- **Acceptance of attempt `k`**: the honestly decoded outer syndrome pattern of the partner
lies in the outer trivial group of the checked sector -/
def accN (x : Bool) (l r : T2T) (p : TPos) (k : ℕ) (F : Finset S) : Prop :=
  (X.stepAt x l r p k).ye F 3 ∈ triv X.kind2 x

lemma blk2_leaf (pi : Bool → ℝ) (mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ) (p : TPos) :
    X.blk2 (.leaf pi mu) p = (fun F c s => (X.leafM p).run F 54 c s (),
      fun F c s => ((X.leafM p).split X.leafQ F 54).fr c s ()) := rfl

lemma blk2_node (x : Bool) (np : ParamsG (Fin 7)) (l r : T2T) (p : TPos) :
    X.blk2 (.node x np l r) p =
      (fun F c s => (X.stepAt x l r p (firstAcc (fun k => X.accN x l r p k F) np.K)).run F 6
          false s c,
       fun F c s => ((X.stepAt x l r p (firstAcc (fun k => X.accN x l r p k F) np.K)).split
          (X.qAt l r p (firstAcc (fun k => X.accN x l r p k F) np.K)) F 6).fr false s c) :=
  rfl

/-! ## 3. Events, regions and the cone data `OConeR` -/

/-- locations of the inner event `e` per inner coordinate (its stage-9 cone) -/
noncomputable def Loc1 (t : T2T) : OEv → Fin 7 → Finset S
  | .leaf p k => (X.leafM p).Lc (ecOf (leafProg X.kind2) k) ()
  | .step p a k c => match subAtG t p with
    | some (.node x _ l r) =>
        (X.stepM x p a (X.stat l ((false, a) :: p)) (X.stat r ((true, a) :: p)) 0 0).Lc
          (ecOf (stepProg x) k) c
    | _ => fun _ => ∅

/-- readings of the inner event `e` (its stage-9 cone) -/
noncomputable def anc1 (t : T2T) : OEv → List (ORd × Bool)
  | .leaf p k => (X.leafM p).Ac (ecOf (leafProg X.kind2) k) ()
  | .step p a k c => match subAtG t p with
    | some (.node x _ l r) =>
        (X.stepM x p a (X.stat l ((false, a) :: p)) (X.stat r ((true, a) :: p)) 0 0).Ac
          (ecOf (stepProg x) k) c
    | _ => []

/-- the bad event of an inner event (as `TwoLevelC.ev1` with `t1 = 1`) -/
noncomputable def evO (t : T2T) (e : OEv) : Finset (Finset S) :=
  Closure.coneBad (J1f X.kA X.embA X.adv) (D1f X.kA X.embA X.adv) (X.Loc1 t e) (X.anc1 t e) 1

/-- outer-tree locations of the classes of the ops `ks` of the raw preparation at `p` -/
noncomputable def locsL (p : TPos) (ks : Finset ℕ) : Finset S :=
  ks.biUnion fun k => (univ : Finset (Bool × Fin 7)).image fun ri => X.embO (.leaf p (k, ri.1) ri.2)

/-- sources of the inner ancilla trees of a set of readings (both sectors) -/
noncomputable def rdsR (rs : Finset ORd) : Finset S :=
  rs.biUnion fun r => R1f X.kA X.embA X.adv (r, false) ∪ R1f X.kA X.embA X.adv (r, true)

/-- leaf old region: the encoder, the NEW data ancilla trees, the whole first EC round -/
noncomputable def leafTR (p : TPos) : Finset S :=
  X.locsL p (range 40) ∪ X.rdsR ((range 7 ∪ Ico 26 40).image (ORd.leaf p))

/-- leaf latest-step region at column `c`: the second-round ECs of block `c` and their
ancilla trees -/
noncomputable def leafLR (p : TPos) (c : Fin 7) : Finset S :=
  X.locsL p {r2 false c, r2 true c} ∪ X.rdsR (({r2 false c, r2 true c} : Finset ℕ).image (ORd.leaf p))

/-- step region of attempt `k`: transversal CX and partner measurement, all columns -/
noncomputable def St0R (p : TPos) (k : ℕ) : Finset S :=
  univ.biUnion fun c => univ.image (fun i => X.embO (.step p k (2, false) c i)) ∪
    univ.image (fun i => X.embO (.step p k (3, true) c i))

/-- column-local step sources: the transversal CX at column `c` -/
noncomputable def St0cR (p : TPos) (k : ℕ) (c : Fin 7) : Finset S :=
  univ.image fun i => X.embO (.step p k (2, false) c i)

/-- fresh region at column `c`: the survivor's ECa, ECb at `c` and their ancilla trees -/
noncomputable def SrcR (p : TPos) (k : ℕ) (c : Fin 7) : Finset S :=
  ({4, 5} : Finset ℕ).biUnion (fun j => (univ : Finset (Bool × Fin 7)).image fun ri =>
    X.embO (.step p k (j, ri.1) c ri.2)) ∪ X.rdsR {ORd.step p k 4 c, ORd.step p k 5 c}

open Classical in
/-- the semantic rejection of attempt `k` of the node at `p` -/
noncomputable def rejR (t : T2T) (p : TPos) (k : ℕ) : Finset (Finset S) :=
  match subAtG t p with
  | some (.node x _ l r) => univ.filter fun F => ¬ X.accN x l r p k F
  | _ => ∅

/-- `p` is a leaf position of `t` -/
def isLeafAt (t : T2T) (p : TPos) : Bool :=
  match subAtG t p with
  | some (.leaf _ _) => true
  | _ => false

/-- `(p, k)` is an attempt of a node of `t` -/
def isAttAt (t : T2T) (p : TPos) (k : ℕ) : Bool :=
  match subAtG t p with
  | some (.node _ np _ _) => decide (k < np.K)
  | _ => false

/-- **The cone data of the outer tree `t`.** The regions are empty at positions and attempts
that do not exist in `t` (so that distinct addresses can have disjoint regions under an
embedding that is injective on the tree's locations only). -/
noncomputable def ocT (t : T2T) : OConeR S OEv (Fin 7) where
  leafT p := if isLeafAt t p then X.leafTR p else ∅
  leafL p c := if isLeafAt t p then X.leafLR p c else ∅
  St0 p k := if isAttAt t p k then X.St0R p k else ∅
  Src p k c := if isAttAt t p k then X.SrcR p k c else ∅
  leafJE p s := univ.image fun b => OEv.leaf p (r1 s b)
  leafDoE _ _ _ := ∅
  leafDlE p s c := {OEv.leaf p (r2 s c)}
  measE p k c := {OEv.step p k 3 c}
  freshE p k s c := {OEv.step p k (fe s) c}
  rejE p k := univ.image fun c => OEv.step p k 3 c
  R := X.rejR t
  St0c p k c := if isAttAt t p k then X.St0cR p k c else ∅

lemma ocT_leafT {t : T2T} {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) : (X.ocT t).leafT p = X.leafTR p := by
  show (if isLeafAt t p then X.leafTR p else ∅) = _
  rw [show isLeafAt t p = true by simp [isLeafAt, hp], if_pos rfl]

lemma ocT_leafL {t : T2T} {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG t p = some (.leaf pi mu)) (c : Fin 7) : (X.ocT t).leafL p c = X.leafLR p c := by
  show (if isLeafAt t p then X.leafLR p c else ∅) = _
  rw [show isLeafAt t p = true by simp [isLeafAt, hp], if_pos rfl]

lemma isAttAt_of {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (hp : subAtG t p = some (.node x np l r)) {k : ℕ} (hk : k < np.K) : isAttAt t p k = true := by
  simp [isAttAt, hp, hk]

lemma ocT_St0 {t : T2T} {p : TPos} {k : ℕ} (h : isAttAt t p k = true) :
    (X.ocT t).St0 p k = X.St0R p k := by
  show (if isAttAt t p k then X.St0R p k else ∅) = _
  rw [h, if_pos rfl]

lemma ocT_Src {t : T2T} {p : TPos} {k : ℕ} (h : isAttAt t p k = true) (c : Fin 7) :
    (X.ocT t).Src p k c = X.SrcR p k c := by
  show (if isAttAt t p k then X.SrcR p k c else ∅) = _
  rw [h, if_pos rfl]

lemma ocT_St0c {t : T2T} {p : TPos} {k : ℕ} (h : isAttAt t p k = true) (c : Fin 7) :
    (X.ocT t).St0c p k c = X.St0cR p k c := by
  show (if isAttAt t p k then X.St0cR p k c else ∅) = _
  rw [h, if_pos rfl]

lemma mem_rejR {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (h : subAtG t p = some (.node x np l r)) (k : ℕ) (F : Finset S) :
    F ∈ X.rejR t p k ↔ ¬ X.accN x l r p k F := by
  simp [rejR, h]

lemma ev_step {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (h : subAtG t p = some (.node x np l r)) (k j : ℕ) (c : Fin 7) {F : Finset S}
    (hF : F ∈ Closure.coneBad (J1f X.kA X.embA X.adv) (D1f X.kA X.embA X.adv)
      ((X.stepAt x l r p k).Lc (ecOf (stepProg x) j) c)
      ((X.stepAt x l r p k).Ac (ecOf (stepProg x) j) c) 1) :
    F ∈ X.evO t (.step p k j c) := by
  simp only [evO, Loc1, anc1, h]
  exact hF

/-- a failing decoder of a step event makes that event bad -/
lemma step_bad {t : T2T} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T} {p : TPos}
    (h : subAtG t p = some (.node x np l r)) {k : ℕ} (hV : (X.stepAt x l r p k).Valid (X.qAt l r p k))
    (j : ℕ) (c : Fin 7) {F : Finset S}
    (hf : Steane.par ((X.stepAt x l r p k).ftmAt (X.qAt l r p k) F j c) ≠ 0) :
    F ∈ X.evO t (.step p k j c) :=
  X.ev_step h k j c (bad_of_ftm _ _ hV (fun _ => rfl) (ne_of_L hf))

/-- a failing decoder of a leaf event makes that event bad -/
lemma leaf_bad (t : T2T) (p : TPos) (k : ℕ) {F : Finset S} (hf : X.fL p F k ≠ 0) :
    F ∈ X.evO t (.leaf p k) :=
  bad_of_ftm _ _ (X.leaf_valid p) (fun _ => rfl) (ne_of_L hf)

/-! ## 4. Soundness -/

variable (t : T2T) (ev : OEv → Finset (Finset S))

/-- the physical realization of the tree defined by the inner events -/
noncomputable abbrev phT : TPhys S (Fin 7) := (X.ocT t).toOCone.ph ev

variable {t ev}

theorem stepAt_valid {x : Bool} {l r : T2T} {p : TPos} {k : ℕ}
    (hl : X.C2ok (X.stat l ((false, k) :: p)) (X.blk2 l ((false, k) :: p)).1
      (X.blk2 l ((false, k) :: p)).2)
    (hr : X.C2ok (X.stat r ((true, k) :: p)) (X.blk2 r ((true, k) :: p)).1
      (X.blk2 r ((true, k) :: p)).2) :
    (X.stepAt x l r p k).Valid (X.qAt l r p k) :=
  step_valid hl hr

/-- **Soundness of the outer tree (the outer filter rule).** For every subtree `t'` of `t` at
position `p` (every node with at least one attempt and admissible `w_min`): (i) the inner
contract `C2ok` of the delivered block w.r.t. its latest-step cone `stat`; (ii) for every fault
set `F` and sector `s`, outside the junk event `(blkT ..).1 s` the vector of the logical values
of the frames of sector `s` is `d + g`, `g` in the outer trivial group, `d` supported on the old
and last dirt of `blkT`. For every adversary and every bad-event family `ev ⊇ evO`. -/
theorem sound (hev : ∀ e, X.evO t e ⊆ ev e) :
    ∀ (t' : T2T) (p : TPos), subAtG t p = some t' → OK2 X.kind2 t' →
      X.C2ok (X.stat t' p) (X.blk2 t' p).1 (X.blk2 t' p).2 ∧
      ∀ (F : Finset S) (s : Bool), Inv (triv X.kind2 s) F ((blkT (X.phT t ev) t'.forget p).1 s)
        (fun c => (blkT (X.phT t ev) t'.forget p).2.1 s c ∪ (blkT (X.phT t ev) t'.forget p).2.2 s c)
        (fun c => Steane.par ((X.blk2 t' p).2 F c s)) := by
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p hp _
    refine ⟨fun F c s hNJ => ?_, fun F s hF => ?_⟩
    · have hI := (X.leafM p).invI X.leafQ (X.leaf_valid p) F 54 c s () hNJ
      have hA := (X.leafM p).invA X.leafQ F 54 c s ()
      refine ⟨hI.1, fun i hi => hI.2 i ?_⟩
      have e : (X.blk2 (.leaf pi mu) p).1 F c s + (X.blk2 (.leaf pi mu) p).2 F c s =
          ((X.leafM p).split X.leafQ F 54).sm c s () := by
        show (X.leafM p).run F 54 c s () + ((X.leafM p).split X.leafQ F 54).fr c s () = _
        rw [hA, add_assoc, pi_add_self, add_zero]
      rw [e] at hi; exact hi
    · have hJ : F ∉ anyEv ev ((X.ocT t).leafJE p s) := hF
      have h1 : ∀ b, X.fL p F (r1 s b) = 0 := by
        intro b
        by_contra hne
        exact hJ (mem_anyEv.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b),
          hev _ (X.leaf_bad t p _ hne)⟩)
      have h := X.leaf_outer p F s h1
      simp only [Lv, Model.frL] at h
      refine ⟨fun b => X.fL p F (r2 s b), ?_, fun b hb => ?_⟩
      · simp only [X.blk2_leaf]
        exact h
      · refine Finset.mem_union_right _ (mem_anyEv.mpr ⟨_, Finset.mem_singleton_self _, ?_⟩)
        exact hev _ (X.leaf_bad t p _ hb)
  | node x np l r ihl ihr =>
    intro p hp hOK
    obtain ⟨hK, hWx, hOKl, hOKr⟩ := hOK
    have hl : ∀ k < np.K, subAtG t ((false, k) :: p) = some l := fun k hk => by
      simpa using subAtG_child hp hk false
    have hr : ∀ k < np.K, subAtG t ((true, k) :: p) = some r := fun k hk => by
      simpa using subAtG_child hp hk true
    have hV : ∀ k < np.K, (X.stepAt x l r p k).Valid (X.qAt l r p k) := fun k hk =>
      X.stepAt_valid (ihl _ (hl k hk) hOKl).1 (ihr _ (hr k hk) hOKr).1
    refine ⟨fun F c s hNJ => ?_, fun F s hF => ?_⟩
    · -- the inner contract of the delivered block, from `invI` of the delivered attempt
      set k0 := firstAcc (fun k => X.accN x l r p k F) np.K with hk0def
      have hk0 : k0 < np.K := firstAcc_lt hK
      have hNJ0 : (X.stepAt x l r p k0).NJ F (cones (X.stepAt x l r p k0).prog 6 false s) c := by
        intro a ha
        exact hNJ a (List.mem_flatMap.mpr ⟨k0, List.mem_range.mpr hk0, ha⟩)
      have hI := (X.stepAt x l r p k0).invI (X.qAt l r p k0) (hV k0 hk0) F 6 false s c hNJ0
      have hA := (X.stepAt x l r p k0).invA (X.qAt l r p k0) F 6 false s c
      rw [X.blk2_node]
      refine ⟨hI.1, fun i hi => ?_⟩
      have e : (X.stepAt x l r p k0).run F 6 false s c +
          ((X.stepAt x l r p k0).split (X.qAt l r p k0) F 6).fr false s c =
          ((X.stepAt x l r p k0).split (X.qAt l r p k0) F 6).sm false s c := by
        rw [hA, add_assoc, pi_add_self, add_zero]
      have hi' : ((X.stepAt x l r p k0).split (X.qAt l r p k0) F 6).sm false s c i ≠ 0 := by
        rw [← e]; exact hi
      rcases hI.2 i hi' with ⟨ℓ, hℓ, hℓF⟩ | ⟨a, ha, haF⟩
      · exact Or.inl ⟨ℓ, Finset.mem_biUnion.mpr ⟨k0, Finset.mem_range.mpr hk0, hℓ⟩, hℓF⟩
      · exact Or.inr ⟨a, List.mem_flatMap.mpr ⟨k0, List.mem_range.mpr hk0, ha⟩, haF⟩
    · -- the outer split: the delivered attempt and the one-check rules
      have hR : ∀ k, F ∈ (X.phT t ev).R p k ↔ ¬ X.accN x l r p k F := fun k => X.mem_rejR hp k F
      have hb : blkT (X.phT t ev) (TTreeG.node x np l r).forget p = nodeEvT (X.phT t ev) np.toP x p
          (fun k => blkT (X.phT t ev) l.forget ((false, k) :: p))
          (fun k => blkT (X.phT t ev) r.forget ((true, k) :: p)) := rfl
      rw [hb] at hF ⊢
      simp only [nodeEvT, Finset.mem_union, not_or] at hF
      obtain ⟨hdel, hpre⟩ := hF
      rw [mem_prefixEv] at hpre
      push Not at hpre
      have hex : ∃ k, k < np.K ∧ X.accN x l r p k F := by
        obtain ⟨j, hj, hjR⟩ := hpre
        exact ⟨j, hj, by_contra fun h => hjR ((hR j).mpr h)⟩
      classical
      have hk0 := Nat.find_spec hex
      have hmin : ∀ j < Nat.find hex, ¬ X.accN x l r p j F :=
        fun j hj h => Nat.find_min hex hj ⟨lt_trans hj hk0.1, h⟩
      set k0 := Nat.find hex with hk0def
      have hfa : firstAcc (fun k => X.accN x l r p k F) np.K = k0 :=
        firstAcc_eq hk0.1 hk0.2 hmin
      have hpre0 : ∀ j < k0, F ∈ (X.phT t ev).R p j := fun j hj => (hR j).mpr (hmin j hj)
      have hnr0 : F ∉ (X.phT t ev).R p k0 := fun h => (hR k0).mp h hk0.2
      have hdeliv : ∀ (D : ℕ → Finset (Finset S)), F ∈ D k0 →
          F ∈ deliv ((X.phT t ev).R p) D np.toP.K :=
        fun D h => mem_deliv.mpr ⟨k0, hk0.1, hpre0, hnr0, h⟩
      have hEv := fun h => hdel (hdeliv _ h)
      -- the frames of the delivered block
      have hout : (fun c => Steane.par ((X.blk2 (.node x np l r) p).2 F c s)) =
          fun c => (X.stepAt x l r p k0).frL (X.qAt l r p k0) F 6 false s c := by
        funext c; rw [X.blk2_node]; simp only; rw [hfa]; rfl
      rw [hout]
      have hIl := (ihl _ (hl k0 hk0.1) hOKl).2 F s
      have hIr := (ihr _ (hr k0 hk0.1) hOKr).2 F s
      have hz : ∀ s' c, Steane.par ((X.stepAt x l r p k0).ftmAt (X.qAt l r p k0) F (fe s') c) ≠ 0 →
          F ∈ (X.phT t ev).f p k0 s' c := fun s' c h =>
        mem_anyEv.mpr ⟨_, Finset.mem_singleton_self _, hev _ (X.step_bad hp (hV k0 hk0.1) _ c h)⟩
      by_cases hs : s = x
      · subst hs
        simp only [if_true] at hEv
        have hWG : ∀ g ∈ triv X.kind2 s, g ≠ 0 → np.toP.wmin ≤ wt g :=
          fun g hg h0 => hWx.trans (triv_wmin X.kind2 s g hg h0)
        have hacc : (fun c => Steane.par ((X.blk2 l ((false, k0) :: p)).2 F c s)) +
            (fun c => Steane.par ((X.blk2 r ((true, k0) :: p)).2 F c s)) +
            (fun c => Steane.par ((X.stepAt s l r p k0).ftmAt (X.qAt l r p k0) F 3 c)) ∈
              triv X.kind2 s := by
          have h := hk0.2
          unfold accN at h
          have e : (X.stepAt s l r p k0).ye F 3 =
              (fun c => Steane.par ((X.blk2 l ((false, k0) :: p)).2 F c s)) +
              (fun c => Steane.par ((X.blk2 r ((true, k0) :: p)).2 F c s)) +
              (fun c => Steane.par ((X.stepAt s l r p k0).ftmAt (X.qAt l r p k0) F 3 c)) := by
            funext c; exact X.s_ye c
          rwa [e] at h
        obtain ⟨d, hd, hds⟩ := check_x hWG hIl hIr
          (y := fun c => Steane.par ((X.stepAt s l r p k0).ftmAt (X.qAt l r p k0) F 3 c))
          (z := fun c => Steane.par ((X.stepAt s l r p k0).ftmAt (X.qAt l r p k0) F (fe s) c))
          (Mc := (X.phT t ev).M p k0) (f := (X.phT t ev).f p k0 s)
          (fun c hc => mem_anyEv.mpr ⟨_, Finset.mem_singleton_self _,
            hev _ (X.step_bad hp (hV k0 hk0.1) 3 c hc)⟩)
          (fun c hc => hz s c hc) hacc hEv
        refine ⟨d, ?_, fun i hi => ?_⟩
        · have e : (fun c => (X.stepAt s l r p k0).frL (X.qAt l r p k0) F 6 false s c) =
              (fun c => Steane.par ((X.blk2 l ((false, k0) :: p)).2 F c s)) +
              (fun c => Steane.par ((X.stepAt s l r p k0).ftmAt (X.qAt l r p k0) F (fe s) c)) := by
            funext c; exact X.s_out_x c
          rw [e]; exact hd
        · rcases Finset.mem_union.mp (hds i hi) with h | h
          · refine Finset.mem_union_right _ (hdeliv _ ?_)
            exact h
          · refine Finset.mem_union_left _ (hdeliv _ ?_)
            simp only [if_true]
            exact h
      · have hso : s = !x := by
          cases s <;> cases x <;> first | rfl | exact absurd rfl hs
        simp only [hs, if_false] at hEv
        obtain ⟨d, hd, hds⟩ := check_o hIl hIr
          (z := fun c => Steane.par ((X.stepAt x l r p k0).ftmAt (X.qAt l r p k0) F (fe s) c))
          (Mc := (X.phT t ev).M p k0) (f := (X.phT t ev).f p k0 s)
          (fun c hc => hz s c hc) hEv
        refine ⟨d, ?_, fun i hi => ?_⟩
        · have e : (fun c => (X.stepAt x l r p k0).frL (X.qAt l r p k0) F 6 false s c) =
              (fun c => Steane.par ((X.blk2 l ((false, k0) :: p)).2 F c s)) +
              (fun c => Steane.par ((X.blk2 r ((true, k0) :: p)).2 F c s)) +
              (fun c => Steane.par ((X.stepAt x l r p k0).ftmAt (X.qAt l r p k0) F (fe s) c)) := by
            funext c; subst hso; exact X.s_out_o c
          rw [e]; exact hd
        · have h := hds i hi
          change F ∈ _ ∪ (_ ∪ _) at h
          rcases Finset.mem_union.mp h with h | h
          · refine Finset.mem_union_left _ (hdeliv _ ?_)
            simp only [hs, if_false]
            exact Finset.mem_union_left _ h
          · rcases Finset.mem_union.mp h with h | h
            · refine Finset.mem_union_left _ (hdeliv _ ?_)
              simp only [hs, if_false]
              exact Finset.mem_union_right _ h
            · exact Finset.mem_union_right _ (hdeliv _ h)

/-- **Soundness at the root.** -/
theorem sound_root (hev : ∀ e, X.evO t e ⊆ ev e) (hOK : OK2 X.kind2 t) :
    X.C2ok (X.stat t []) (X.blk2 t []).1 (X.blk2 t []).2 ∧
    ∀ (F : Finset S) (s : Bool), F ∉ (blkT (X.phT t ev) t.forget []).1 s →
      ∃ d : Fin 7 → ZMod 2, (fun c => Steane.par ((X.blk2 t []).2 F c s)) + d ∈ triv X.kind2 s ∧
        ∀ c, d c ≠ 0 → F ∈ (blkT (X.phT t ev) t.forget []).2.1 s c ∪
          (blkT (X.phT t ev) t.forget []).2.2 s c :=
  have h := X.sound hev t [] rfl hOK
  ⟨h.1, fun F s hF => h.2 F s hF⟩

/-- **The acceptance rule of `GoodCR`, from the semantics.** A rejected attempt implies junk or
dirt (old or last) of an input in the checked sector, or a bad measurement event of the step. -/
theorem accept_rule (hev : ∀ e, X.evO t e ⊆ ev e) {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    {p : TPos} (hp : subAtG t p = some (.node x np l r)) (hOK : OK2 X.kind2 (.node x np l r))
    {k : ℕ} (hk : k < np.K) (F : Finset S) (hF : F ∈ (X.ocT t).R p k) :
    F ∈ (blkT (X.phT t ev) l.forget ((false, k) :: p)).1 x ∨
      F ∈ (blkT (X.phT t ev) r.forget ((true, k) :: p)).1 x ∨
      (∃ c, F ∈ (blkT (X.phT t ev) l.forget ((false, k) :: p)).2.1 x c ∪
        (blkT (X.phT t ev) l.forget ((false, k) :: p)).2.2 x c) ∨
      (∃ c, F ∈ (blkT (X.phT t ev) r.forget ((true, k) :: p)).2.1 x c ∪
        (blkT (X.phT t ev) r.forget ((true, k) :: p)).2.2 x c) ∨
      F ∈ anyEv ev ((X.ocT t).rejE p k) := by
  have hR : F ∈ (X.ocT t).R p k ↔ ¬ X.accN x l r p k F := X.mem_rejR hp k F
  rw [hR] at hF
  obtain ⟨hK, _, hOKl, hOKr⟩ := hOK
  have hl : subAtG t ((false, k) :: p) = some l := by simpa using subAtG_child hp hk false
  have hr : subAtG t ((true, k) :: p) = some r := by simpa using subAtG_child hp hk true
  have hV : (X.stepAt x l r p k).Valid (X.qAt l r p k) :=
    X.stepAt_valid (X.sound hev l _ hl hOKl).1 (X.sound hev r _ hr hOKr).1
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨dA, hdA, hdAs⟩ := (X.sound hev l _ hl hOKl).2 F x h1
  obtain ⟨dB, hdB, hdBs⟩ := (X.sound hev r _ hr hOKr).2 F x h2
  have hdA0 : dA = 0 := funext fun i => by_contra fun hne => h3 i (hdAs i hne)
  have hdB0 : dB = 0 := funext fun i => by_contra fun hne => h4 i (hdBs i hne)
  rw [hdA0, add_zero] at hdA
  rw [hdB0, add_zero] at hdB
  have hy : ∀ c, Steane.par ((X.stepAt x l r p k).ftmAt (X.qAt l r p k) F 3 c) = 0 := by
    intro c
    by_contra hne
    exact h5 (mem_anyEv.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c),
      hev _ (X.step_bad hp hV 3 c hne)⟩)
  apply hF
  unfold accN
  have e : (X.stepAt x l r p k).ye F 3 =
      (fun c => Steane.par ((X.blk2 l ((false, k) :: p)).2 F c x)) +
      (fun c => Steane.par ((X.blk2 r ((true, k) :: p)).2 F c x)) := by
    funext c
    have hs : (X.stepAt x l r p k).ye F 3 c = Steane.par ((X.blk2 l ((false, k) :: p)).2 F c x) +
        Steane.par ((X.blk2 r ((true, k) :: p)).2 F c x) +
        Steane.par ((X.stepAt x l r p k).ftmAt (X.qAt l r p k) F 3 c) := X.s_ye c
    rw [hs, hy c, add_zero]; rfl
  rw [e]
  exact (triv X.kind2 x).add_mem hdA hdB

end OCtx

end FactoryOuter

#print axioms FactoryOuter.OCtx.sound
#print axioms FactoryOuter.OCtx.sound_root
#print axioms FactoryOuter.OCtx.accept_rule

end FTQC
