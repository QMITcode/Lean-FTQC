/-
Stage 10B, part 4: the inner ancillas packaged for the closure theorem (`TreeHypG`) and for
the semantic pattern model of stage 9 (`ConeSem.Model.Valid`, fields `c1_nrm`, `c1_stb`,
`c1_dirt`).

An inner READING is a pair `q = (r, s)`: an inner ancilla `r : R1` and the sector `s` in which
it is read (stage 9). Ancilla `r` has a kind `kindA r` (`false` = |0>, `true` = |+>) and an
embedding `embA r : Loc → S` of the locations of its tree `treeOf (kindA r)`. All the
ancillas share the global fault set `F` and adversary `adv`.

* `inner_treeHypG`: the inner-tree fields `A_base`, `A_adm`, `A_good`, `eR1`, `eJ1`, `eD1`,
  `epi1`, `emu1` of `Columns.TwoLevelC.TreeHypG` for `tA = tAf kindA`, `phA = phAf ..`,
  `sA = Prod.snd`, for every program `X` whose inner-ancilla fields are `R1f, J1f, D1f, pi1f,
  mu1f`.
* `valid_c1`: for every stage-9 `Model` whose code is the Steane code in both sectors, whose
  inner inputs `inp1` are the honest delivered patterns `inp1f` and whose `J1`, `D1`, `stb1`
  are `J1f`, `D1f`, `stb1f`, and every `Split` with `d1 = d1f`: the three inner-reading fields
  of `Valid`. `valid_of` assembles `Valid` from them and the other six fields.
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
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerGood

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace FactoryInner

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] [Fintype S] {R1 : Type*}
variable (kindA : R1 → Bool) (embA : R1 → Loc → S) (adv : Finset S → S → V)

/-- the tree of reading `q` -/
noncomputable def tAf (q : R1 × Bool) : T7 := treeOf (kindA q.1)
/-- the physical data of reading `q` -/
noncomputable def phAf (q : R1 × Bool) : Phys S (Fin 7) :=
  physT (kindA q.1) (embA q.1) adv (treeOf (kindA q.1))

/-- sources, junk, dirt and numbers of reading `q` (the `TreeHypG` values) -/
noncomputable def R1f (q : R1 × Bool) : Finset S := srcN (phAf kindA embA adv q) (tAf kindA q) []
noncomputable def J1f (q : R1 × Bool) : Finset (Finset S) :=
  (blkN (phAf kindA embA adv q) (tAf kindA q) []).1 q.2
noncomputable def D1f (q : R1 × Bool) : Fin 7 → Finset (Finset S) :=
  (blkN (phAf kindA embA adv q) (tAf kindA q) []).2 q.2
noncomputable def pi1f (q : R1 × Bool) : ℝ := (numsN (tAf kindA q)).1 q.2
noncomputable def mu1f (q : R1 × Bool) : Finset (Fin 7) → ℝ := (numsN (tAf kindA q)).2 q.2

/-- the honest pattern of reading `q`: sector `q.2` of the block delivered by ancilla `q.1` -/
noncomputable def inp1f (q : R1 × Bool) (F : Finset S) : Fin 7 → ZMod 2 :=
  outT (kindA q.1) (embA q.1) adv F (tAf kindA q) [] q.2

open Classical in
/-- the small part of reading `q` (a chosen split; `0` when there is none, e.g. on junk) -/
noncomputable def d1f (q : R1 × Bool) (F : Finset S) : Fin 7 → ZMod 2 :=
  if h : ∃ d : Fin 7 → ZMod 2, inp1f kindA embA adv q F + d ∈ triv (kindA q.1) q.2 ∧
      ∀ i, d i ≠ 0 → F ∈ D1f kindA embA adv q i then h.choose else 0

/-- reading `q` is stabilizer-type iff the sector is the one whose trivial group is `Stb`
(|0>: X, |+>: Z) -/
def stb1f (q : R1 × Bool) : Bool := decide (kindA q.1 = q.2)

/-- **The split of every inner reading** (no hypothesis on weights or embeddings needed). -/
theorem c1 (q : R1 × Bool) (F : Finset S) (hF : F ∉ J1f kindA embA adv q) :
    inp1f kindA embA adv q F + d1f kindA embA adv q F ∈ triv (kindA q.1) q.2 ∧
      ∀ i, d1f kindA embA adv q F i ≠ 0 → F ∈ D1f kindA embA adv q i := by
  have h : ∃ d : Fin 7 → ZMod 2, inp1f kindA embA adv q F + d ∈ triv (kindA q.1) q.2 ∧
      ∀ i, d i ≠ 0 → F ∈ D1f kindA embA adv q i :=
    sound_root (kindA q.1) (embA q.1) adv (treeOf (kindA q.1)) (wminOK_treeOf (kindA q.1)) F q.2 hF
  unfold d1f
  rw [dif_pos h]
  exact h.choose_spec

theorem c1_nrm (q : R1 × Bool) (F : Finset S) (hF : F ∉ J1f kindA embA adv q) :
    inp1f kindA embA adv q F + d1f kindA embA adv q F ∈ Pattern.Steane.Nrm :=
  triv_le_nrm _ _ (c1 kindA embA adv q F hF).1

theorem c1_stb (q : R1 × Bool) (F : Finset S) (hF : F ∉ J1f kindA embA adv q)
    (hs : stb1f kindA q = true) :
    inp1f kindA embA adv q F + d1f kindA embA adv q F ∈ Pattern.Steane.Stb := by
  have h := (c1 kindA embA adv q F hF).1
  rwa [triv_stb (of_decide_eq_true hs)] at h

/-- **The inner-tree fields of `TreeHypG`.** For every program `X` whose inner-ancilla
fields are the values above, with weights `0 ≤ w ≤ 10⁻⁶` on the locations of every ancilla
and every ancilla's embedding injective on its locations. -/
theorem inner_treeHypG {Cc ι Q2 Ω : Type*} (X : Columns.TwoLevelC S (Fin 7) Cc ι (R1 × Bool) Q2 Ω)
    (w : S → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ r, ∀ ℓ ∈ locs (treeOf (kindA r)) [], w (embA r ℓ) ≤ Steane.p)
    (hinj : ∀ r, Set.InjOn (embA r) (locs (treeOf (kindA r)) [] : Set Loc))
    (hR : X.R1 = R1f kindA embA adv) (hJ : X.J1 = J1f kindA embA adv)
    (hD : X.D1 = D1f kindA embA adv) (hpi : X.pi1 = pi1f kindA)
    (hmu : X.mu1 = mu1f kindA) :
    (∀ q, ∀ a b : Addr, a ≠ b →
      Disjoint ((phAf kindA embA adv q).base a) ((phAf kindA embA adv q).base b)) ∧
    (∀ q, AdmN (tAf kindA q)) ∧
    (∀ q, GoodN (phAf kindA embA adv q) w (tAf kindA q) []) ∧
    (∀ q, X.R1 q = srcN (phAf kindA embA adv q) (tAf kindA q) []) ∧
    (∀ q, X.J1 q = (blkN (phAf kindA embA adv q) (tAf kindA q) []).1 q.2) ∧
    (∀ q, X.D1 q = (blkN (phAf kindA embA adv q) (tAf kindA q) []).2 q.2) ∧
    (∀ q, X.pi1 q = (numsN (tAf kindA q)).1 q.2) ∧
    (∀ q, X.mu1 q = (numsN (tAf kindA q)).2 q.2) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => by rw [hR]; rfl,
    fun q => by rw [hJ]; rfl, fun q => by rw [hD]; rfl, fun q => by rw [hpi]; rfl,
    fun q => by rw [hmu]; rfl⟩
  · exact (inner_tree (kindA q.1) (embA q.1) adv hw0 (hwp q.1) (hinj q.1)).1
  · exact admN_treeOf _
  · exact (inner_tree (kindA q.1) (embA q.1) adv hw0 (hwp q.1) (hinj q.1)).2.2.1

/-- **The contract of every inner reading** (cover form), from the tree theorem of stage 5:
the junk event is covered inside the ancilla's sources with weight `≤ π`, every moment event
with weight `≤ μ`. -/
theorem inner_contract (w : S → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ r, ∀ ℓ ∈ locs (treeOf (kindA r)) [], w (embA r ℓ) ≤ Steane.p)
    (hinj : ∀ r, Set.InjOn (embA r) (locs (treeOf (kindA r)) [] : Set Loc)) (q : R1 × Bool) :
    Contract w (R1f kindA embA adv q) (J1f kindA embA adv q) (D1f kindA embA adv q)
      (pi1f kindA q) (mu1f kindA q) :=
  Closure.inner_anc_of_tree hw0 (phAf kindA embA adv q) (tAf kindA q)
    (inner_tree (kindA q.1) (embA q.1) adv hw0 (hwp q.1) (hinj q.1)).1 (admN_treeOf _)
    (inner_tree (kindA q.1) (embA q.1) adv hw0 (hwp q.1) (hinj q.1)).2.2.1 q.2

/-- probability form: under a local-stochastic law with weights `w`, the junk event of a
reading has probability at most `π` -/
theorem inner_junk_pr (w : S → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwp : ∀ r, ∀ ℓ ∈ locs (treeOf (kindA r)) [], w (embA r ℓ) ≤ Steane.p)
    (hinj : ∀ r, Set.InjOn (embA r) (locs (treeOf (kindA r)) [] : Set Loc)) (q : R1 × Bool)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P (J1f kindA embA adv q) ≤ pi1f kindA q :=
  (Contract.pr hP hLS (inner_contract kindA embA adv w hw0 hwp hinj q)).1

/-! ## The finite location type -/

/-- the finite type of the locations of the tree `t` (at the root position) -/
abbrev TLoc (t : T7) := ↥(locs t [])

/-- an embedding of the finite location type, extended to all of `Loc` by a default -/
noncomputable def extEmb {t : T7} (e : TLoc t ↪ S) (s0 : S) : Loc → S :=
  fun ℓ => if h : ℓ ∈ locs t [] then e ⟨ℓ, h⟩ else s0

lemma extEmb_injOn {t : T7} (e : TLoc t ↪ S) (s0 : S) :
    Set.InjOn (extEmb e s0) (locs t [] : Set Loc) := by
  intro a ha b hb hab
  unfold extEmb at hab
  rw [dif_pos (Finset.mem_coe.mp ha), dif_pos (Finset.mem_coe.mp hb)] at hab
  exact congrArg Subtype.val (e.injective hab)

/-! ## The stage-9 contract -/

section Model

variable {Cc : Type*} [Fintype Cc] [DecidableEq Cc] [DecidableEq R1] {B : Type} [DecidableEq B]

/-- **The inner-reading fields of `ConeSem.Model.Valid`**, for a model whose inner inputs are
the honest delivered patterns of the factory (with the model's own adversary). -/
theorem valid_c1 (M : ConeSem.Model S (Fin 7) Cc R1 B) (Q : ConeSem.Split S (Fin 7) Cc R1)
    (hcode : ∀ s, M.code s = Pattern.Steane.code)
    (hinp : M.inp1 = inp1f kindA embA M.adv) (hd : Q.d1 = d1f kindA embA M.adv)
    (hJ : M.J1 = J1f kindA embA M.adv) (hD : M.D1 = D1f kindA embA M.adv)
    (hstb : M.stb1 = stb1f kindA) :
    (∀ r F, F ∉ M.J1 r → M.aC Q F r ∈ (M.code r.2).Nrm) ∧
    (∀ r F, F ∉ M.J1 r → M.stb1 r = true → M.aC Q F r ∈ (M.code r.2).Stb) ∧
    (∀ r F i, F ∉ M.J1 r → Q.d1 r F i ≠ 0 → F ∈ M.D1 r i) := by
  have haC : ∀ r F, M.aC Q F r = inp1f kindA embA M.adv r F + d1f kindA embA M.adv r F := by
    intro r F
    unfold ConeSem.Model.aC
    rw [hinp, hd]
  refine ⟨fun r F hF => ?_, fun r F hF hs => ?_, fun r F i hF hi => ?_⟩
  · rw [haC, hcode]
    rw [hJ] at hF
    exact c1_nrm kindA embA M.adv r F hF
  · rw [haC, hcode]
    rw [hJ] at hF
    rw [hstb] at hs
    exact c1_stb kindA embA M.adv r F hF hs
  · rw [hJ] at hF
    rw [hd] at hi
    rw [hD]
    exact (c1 kindA embA M.adv r F hF).2 i hi

/-- `Valid` from the factory's inner fields and the remaining six fields. -/
theorem valid_of (M : ConeSem.Model S (Fin 7) Cc R1 B) (Q : ConeSem.Split S (Fin 7) Cc R1)
    (hcode : ∀ s, M.code s = Pattern.Steane.code)
    (hinp : M.inp1 = inp1f kindA embA M.adv) (hd : Q.d1 = d1f kindA embA M.adv)
    (hJ : M.J1 = J1f kindA embA M.adv) (hD : M.D1 = D1f kindA embA M.adv)
    (hstb : M.stb1 = stb1f kindA)
    (c2_nrm : ∀ q c F, (∀ a ∈ M.K2anc q c, F ∉ M.J1 a) → M.oC Q F q c ∈ (M.code q.2).Nrm)
    (c2_dirt : ∀ q c F i, (∀ a ∈ M.K2anc q c, F ∉ M.J1 a) → Q.d2 q c F i ≠ 0 →
      (∃ ℓ ∈ M.K2loc q c i, ℓ ∈ F) ∨ ∃ a ∈ M.K2anc q c, F ∈ M.D1 a i)
    (o_nrm : ∀ q F, F ∉ M.J2 q → M.yC Q F q ∈ (M.code2 q.2).Nrm)
    (o_stb : ∀ q F, F ∉ M.J2 q → M.stb2 q = true → M.yC Q F q ∈ (M.code2 q.2).Stb)
    (o_dirt : ∀ q F c, F ∉ M.J2 q → Q.oy q F c ≠ 0 → F ∈ M.D2 q c) :
    M.Valid Q :=
  have h := valid_c1 kindA embA M Q hcode hinp hd hJ hD hstb
  { c1_nrm := h.1, c1_stb := h.2.1, c1_dirt := h.2.2, c2_nrm := c2_nrm, c2_dirt := c2_dirt,
    o_nrm := o_nrm, o_stb := o_stb, o_dirt := o_dirt }

end Model

end FactoryInner

#print axioms FactoryInner.c1
#print axioms FactoryInner.inner_treeHypG
#print axioms FactoryInner.valid_c1
#print axioms FactoryInner.valid_of
#print axioms FactoryInner.inner_contract
#print axioms FactoryInner.inner_junk_pr
#print axioms FactoryInner.extEmb_injOn

end FTQC
