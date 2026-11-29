/-
Stage 12, part 1: the ONE concrete run of the two-level Steane program `ConeDemo.prog2`.

* `GLoc`: symbolic global locations: program location classes `prog κ c i`, locations of the
  inner trees of the program's own readings `pin k c ℓ`, the symbolic locations of the three
  outer purification trees `fac b x` (`x : SLoc` of tree `b`), and one spare copy `dum ℓ` of the
  inner-tree locations, used only by readings that nothing consumes (so that EVERY reading of the
  infinite reading type has an injective inner-tree embedding, as `inner_treeHypG` requires).
* `Univ : Finset GLoc`: the locations that exist; `S := Option ULoc`, `ULoc = {g // g ∈ Univ}`
  (one junk point `none`, which no used location maps to);
  `embG : GLoc → S`, injective on `Univ`. Every injectivity hypothesis of the earlier stages
  follows from `embG_injOn`.
* the three outer trees: `b = 0` the zero2 of op 0 (Q), `b = 1` the plus2 of op 4, `b = 2` the
  zero2 of op 5; `tree b = zero2K tabK / plus2K tabK`; `ctx adv b : OCtx S`.
* inner readings `R1 := (ℕ × Fin 7) ⊕ (Fin 3 × ORd)`: program readings `(k, c)` and the
  readings of tree `b`; kinds `kindG`, embeddings `embAG` of their inner trees.
* inner events `Ev := (ℕ × Fin 7) ⊕ (Fin 3 × OEv)`.
* the program model `M adv`, its split `Q adv`, and the closure data `X adv`.
Everything is parametrized only by the adversary `adv`.
-/
import Mathlib
import FTQC.Circuit.ConeDemo
import FTQC.Columns.ClosureColR
import FTQC.Steane.SteaneKSkel
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterPack
import FTQC.Factory.FactoryOuterSMap
import FTQC.Factory.FactoryOuterSShape
import FTQC.Factory.FactoryOuterSHyp
import FTQC.Factory.FactoryOuterSGood
import FTQC.Factory.FactoryOuterSCone

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

/-! ## 1. Indices -/

/-- outer kind of factory `b`: `false` = |0>_L (b = 0, 2), `true` = |+>_L (b = 1) -/
def kind2 (b : Fin 3) : Bool := decide (b = 1)

/-- the outer tree of factory `b` -/
noncomputable def tree (b : Fin 3) : T2T := if kind2 b then plus2K tabK else zero2K tabK

/-- the factory delivering the outer reading of op `k` (0 → 0, 4 → 1, 5 → 2) -/
def tb (k : ℕ) : Fin 3 := if k = 4 then 1 else if k = 5 then 2 else 0

/-- kind of the program's inner reading of op `k` (ECa ops 2, 6: |+>; ECb ops 3, 7: |0>) -/
def kindP (k : ℕ) : Bool := decide (k = 2 ∨ k = 6)

/-- inner readings: program `(k, c)`, factory `(b, r)` -/
abbrev R1 := (ℕ × Fin 7) ⊕ (Fin 3 × ORd)

/-- inner decoding events: program `(k, c)`, factory `(b, e)` -/
abbrev Ev := (ℕ × Fin 7) ⊕ (Fin 3 × OEv)

/-- symbolic global locations -/
inductive GLoc
  | prog (κ : ℕ × Bool) (c : Fin 7) (i : Fin 7)
  | pin (k : ℕ) (c : Fin 7) (ℓ : Loc)
  | fac (b : Fin 3) (x : SLoc)
  | dum (ℓ : Loc)
  deriving DecidableEq

/-- the program's inner readings -/
def progRds : Finset (ℕ × Fin 7) := ({2, 3, 6, 7} : Finset ℕ) ×ˢ univ

/-- the program's location classes -/
irreducible_def progLocs : Finset GLoc :=
  (((range 10 ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset (Fin 7))) ×ˢ (univ : Finset (Fin 7))).image
    fun x => GLoc.prog x.1.1 x.1.2 x.2

/-- the locations of the inner trees of the program's readings -/
noncomputable irreducible_def pinLocs : Finset GLoc :=
  progRds.biUnion fun r => (locs (treeOf (kindP r.1)) []).image (GLoc.pin r.1 r.2)

/-- the symbolic locations of the three outer trees -/
noncomputable irreducible_def facLocs : Finset GLoc :=
  univ.biUnion fun b => (TLs (kind2 b) (tree b)).image (GLoc.fac b)

/-- one spare copy of the inner-tree locations, used by the (never consumed) readings outside
the program and the trees, so that every reading's embedding is injective on its tree -/
noncomputable irreducible_def dumLocs : Finset GLoc :=
  (locs (treeOf false) [] ∪ locs (treeOf true) []).image GLoc.dum

/-- **the locations of the run** -/
noncomputable irreducible_def Univ : Finset GLoc := progLocs ∪ pinLocs ∪ facLocs ∪ dumLocs

/-- the existing locations as a type -/
def ULoc : Type := {g : GLoc // g ∈ Univ}

noncomputable instance : Fintype ULoc := Finset.Subtype.fintype Univ
instance : DecidableEq ULoc := inferInstanceAs (DecidableEq {g : GLoc // g ∈ Univ})

/-- **the physical locations**: the locations of the run and one junk point -/
abbrev S := Option ULoc

/-- the embedding of the symbolic locations -/
noncomputable def embG (g : GLoc) : S :=
  if h : g ∈ Univ then some (⟨g, h⟩ : {g : GLoc // g ∈ Univ}) else none

theorem embG_injOn : Set.InjOn embG (Univ : Set GLoc) := by
  intro a ha b hb hab
  have ha' : a ∈ Univ := ha
  have hb' : b ∈ Univ := hb
  unfold embG at hab
  rw [dif_pos ha', dif_pos hb'] at hab
  exact congrArg Subtype.val (Option.some.inj hab)

lemma fac_mem_Univ {b : Fin 3} {x : SLoc} (h : x ∈ TLs (kind2 b) (tree b)) : GLoc.fac b x ∈ Univ := by
  rw [Univ_def]
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rw [facLocs_def]
  rw [Finset.mem_biUnion]
  exact ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem _ h⟩

lemma pin_mem_Univ {k : ℕ} {c : Fin 7} {ℓ : Loc} (hk : (k, c) ∈ progRds)
    (h : ℓ ∈ locs (treeOf (kindP k)) []) : GLoc.pin k c ℓ ∈ Univ := by
  rw [Univ_def]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rw [pinLocs_def]
  rw [Finset.mem_biUnion]
  exact ⟨(k, c), hk, Finset.mem_image_of_mem _ h⟩

lemma prog_mem_Univ {κ : ℕ × Bool} {c i : Fin 7} (hk : κ.1 < 10) : GLoc.prog κ c i ∈ Univ := by
  rw [Univ_def]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [progLocs_def]
  rw [Finset.mem_image]
  refine ⟨((κ, c), i), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact hk

lemma dum_mem_Univ {k : Bool} {ℓ : Loc} (h : ℓ ∈ locs (treeOf k) []) : GLoc.dum ℓ ∈ Univ := by
  rw [Univ_def]
  apply Finset.mem_union_right
  rw [dumLocs_def]
  refine Finset.mem_image_of_mem _ ?_
  cases k
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

/-- the weights: `10⁻⁶` everywhere -/
noncomputable def w : S → ℝ := fun _ => 1 / 10 ^ 6

/-- readings of factory `b` as global readings -/
def lift (b : Fin 3) (a : ORd × Bool) : R1 × Bool := (.inr (b, a.1), a.2)

lemma lift_injective (b : Fin 3) : Function.Injective (lift b) := by
  intro a a' h
  simp only [lift, Prod.mk.injEq, Sum.inr.injEq] at h
  exact Prod.ext h.1.2 h.2

/-- kinds of the global inner readings -/
def kindG : R1 → Bool
  | .inl r => kindP r.1
  | .inr r => kindO (kind2 r.1) r.2

/-- embeddings of the inner trees of the global readings -/
noncomputable def embAG : R1 → Loc → S
  | .inl r => fun ℓ => if r ∈ progRds then embG (.pin r.1 r.2 ℓ) else embG (.dum ℓ)
  | .inr r => fun ℓ => if r.2 ∈ oRds (tree r.1) [] then embG (.fac r.1 (.inr (r.2, ℓ)))
      else embG (.dum ℓ)

/-- events of factory `b` as global events -/
def fB (b : Fin 3) : OEv ↪ Ev := ⟨fun e => .inr (b, e), fun e e' h => by
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2⟩

/-- outer events of the program: X ec2, Z ec2, X out, Z out -/
def oev : Fin 4 → ℕ := ![4, 5, 8, 9]

section Run

variable (adv : Finset S → S → V)

/-! ## 2. The three outer trees -/

/-- **factory `b`**: its outer kind, its locations embedded by `embG ∘ fac b`, the common
adversary -/
noncomputable def ctx (b : Fin 3) : OCtx S where
  kind2 := kind2 b
  embO o := embG (.fac b (.inl o))
  embA r ℓ := if r ∈ oRds (tree b) [] then embG (.fac b (.inr (r, ℓ))) else embG (.dum ℓ)
  adv := adv

/-- inner-event cones of factory `b`, trimmed to the events of its tree -/
noncomputable def LocF (b : Fin 3) (e : OEv) : Fin 7 → Finset S :=
  if e ∈ oEvs (tree b) [] then (ctx adv b).Loc1 (tree b) e else fun _ => ∅

noncomputable def ancF (b : Fin 3) (e : OEv) : List (R1 × Bool) :=
  if e ∈ oEvs (tree b) [] then ((ctx adv b).anc1 (tree b) e).map (lift b) else []

/-- the bad event of the inner event `e` of factory `b` (the `X.ev1` of the global event) -/
noncomputable def evB (b : Fin 3) (e : OEv) : Finset (Finset S) :=
  Closure.coneBad (J1f kindG embAG adv) (D1f kindG embAG adv) (LocF adv b e) (ancF adv b e) 1

/-- the same, padded off the tree with the factory's own semantic event -/
noncomputable def evP (b : Fin 3) : OEv → Finset (Finset S) :=
  OCtx.evPad (ctx adv b) (tree b) (evB adv b)

/-- the delivered block `(junk, old dirt, last dirt)` of factory `b` -/
noncomputable def blkB (b : Fin 3) :=
  blkT ((ctx adv b).phT (tree b) (evP adv b)) (tree b).forget []

/-! ## 3. The program model -/

/-- **The program model**: `prog2` on the Steane code at both levels; program locations
`embG ∘ prog`; program readings `(k, c)`; the outer readings of ops 0, 4, 5 are the honest root
blocks of factories `tb k` with their latest-step cones, junk and dirt; inner readings are the
honest root blocks of their inner trees. One adversary everywhere. -/
noncomputable def M : Model S (Fin 7) (Fin 7) R1 Unit where
  code := fun _ => Pattern.Steane.code
  code2 := fun _ => Pattern.Steane.code
  prog := ConeDemo.prog2
  loc := fun κ c i => embG (.prog κ c i)
  rd := fun k c => .inl (k, c)
  K2loc := fun q c i => ((ctx adv (tb q.1)).stat (tree (tb q.1)) []).1 c q.2 i
  K2anc := fun q c => (((ctx adv (tb q.1)).stat (tree (tb q.1)) []).2 c q.2).map (lift (tb q.1))
  J1 := J1f kindG embAG adv
  D1 := D1f kindG embAG adv
  stb1 := stb1f kindG
  J2 := fun q => (blkB adv (tb q.1)).1 q.2
  D2 := fun q c => (blkB adv (tb q.1)).2.1 q.2 c ∪ (blkB adv (tb q.1)).2.2 q.2 c
  stb2 := fun q => decide (kind2 (tb q.1) = q.2)
  adv := adv
  inp1 := inp1f kindG embAG adv
  inp2 := fun q c F => ((ctx adv (tb q.1)).blk2 (tree (tb q.1)) []).1 F c q.2

/-- **The split**: inner readings by the factory's choice `d1f`; outer readings: small part
`honest + frame` of the delivered root block, outer small part `oyR` of the root -/
noncomputable def Q : Split S (Fin 7) (Fin 7) R1 where
  d1 := d1f kindG embAG adv
  d2 := fun q c F => ((ctx adv (tb q.1)).blk2 (tree (tb q.1)) []).1 F c q.2 +
    ((ctx adv (tb q.1)).blk2 (tree (tb q.1)) []).2 F c q.2
  oy := fun q F => (ctx adv (tb q.1)).oyR (tree (tb q.1)) (evP adv (tb q.1)) F q.2

/-! ## 4. The closure data -/

/-- the cone of the program event `(k, c)` (its `RegE`) -/
noncomputable def regP (r : ℕ × Fin 7) : Finset S :=
  univ.biUnion ((M adv).Lc (ecOf ConeDemo.prog2 r.1) r.2) ∪
    ((M adv).Ac (ecOf ConeDemo.prog2 r.1) r.2).dedup.toFinset.biUnion (R1f kindG embAG adv)

/-- the outer cone data of factory `b` with events renamed into `Ev` -/
noncomputable def ocB (b : Fin 3) : OConeR S Ev (Fin 7) := ((ctx adv b).ocT (tree b)).mapE (fB b)

/-- the physical tree of factory `b` with the global bad events -/
noncomputable def phB (b : Fin 3) : TPhys S (Fin 7) := ((ctx adv b).ocT (tree b)).toOCone.ph (evB adv b)

/-- the program events of outer event `o` at column `c` -/
def evsAt (o : Fin 4) (c : Fin 7) : Finset Ev :=
  ((oecOf ConeDemo.prog2 (oev o)).evs.map fun k => (Sum.inl (k, c) : Ev)).toFinset

/-- **The closure data of the run.** -/
noncomputable def X : TwoLevelC S (Fin 7) (Fin 7) Ev (R1 × Bool) (ℕ × Bool) (Fin 4) where
  R1 := R1f kindG embAG adv
  J1 := J1f kindG embAG adv
  D1 := D1f kindG embAG adv
  pi1 := pi1f kindG
  mu1 := mu1f kindG
  Loc1 := fun e => match e with
    | .inl r => (M adv).Lc (ecOf ConeDemo.prog2 r.1) r.2
    | .inr r => LocF adv r.1 r.2
  anc1 := fun e => match e with
    | .inl r => ((M adv).Ac (ecOf ConeDemo.prog2 r.1) r.2).dedup
    | .inr r => ancF adv r.1 r.2
  Fail := fun e => match e with
    | .inl r => (M adv).Fail (Q adv) r.1 r.2
    | .inr _ => ∅
  t1 := 1
  T2 := fun q => oldT (phB adv (tb q.1)) (tree (tb q.1)).forget []
  L2 := fun q => lastT (phB adv (tb q.1)) (tree (tb q.1)).forget []
  J2 := (M adv).J2
  D2 := (M adv).D2
  pi2 := fun q => (numsTG (tree (tb q.1))).1 q.2
  mu2 := fun q => wholeMu ((numsTG (tree (tb q.1))).2 q.2)
  inner2 := evsAt
  Col := fun o c => ((oecOf ConeDemo.prog2 (oev o)).evs.map fun k => (k, c)).toFinset.biUnion
    (regP adv)
  anc2 := fun o => (oecOf ConeDemo.prog2 (oev o)).rds
  Exc := fun o => (M adv).Exc (Q adv) (oev o)
  t2 := 1
  del2 := {(0, false), (0, true), (4, false), (4, true), (5, false), (5, true)}

/-! ## 5. The tree data of `TreeHypR` -/

noncomputable def tA : R1 × Bool → NTree (Fin 7) := tAf kindG
noncomputable def phA : R1 × Bool → Phys S (Fin 7) := phAf kindG embAG adv
def sA : R1 × Bool → Bool := Prod.snd
noncomputable def tB : ℕ × Bool → TTreeG (Fin 7) := fun q => tree (tb q.1)
noncomputable def oc : ℕ × Bool → OConeR S Ev (Fin 7) := fun q => ocB adv (tb q.1)
def sB : ℕ × Bool → Bool := Prod.snd

/-- **the bad event of the theorem**: the hierarchical decoding (inner decoder per column,
inner logical value, outer decoder, outer logical value) of the output block in the X sector
(op 8, `out X`) has a logical error, in the honest run of the model with faults `F` -/
noncomputable def badX : Finset (Finset S) :=
  univ.filter fun F => ((M adv).code2 false).lbit ((M adv).ye F 8) ≠ 0

end Run

end Assembly

end FTQC
