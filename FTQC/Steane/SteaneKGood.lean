/-
Stage 11N, part 2: the weight of an inner event from its shape, and the NUMERIC fields of
`GoodCR` (`OuterConeR.lean`) for the trees `zero2K`, `plus2K` reduced to shape facts.

* `v_shape`: an event with `L` locations at every coordinate, `np` consumed |+> and `nz`
  consumed |0> readings, all read in sector `s`, without repetitions, has `X.v w e = vS (L,np,nz) s`
  (any program `X`, any event; the inner readings' numbers are those of `zeroT`/`plusT`,
  `InnerNums`, which `innerNums_of` gets from `TreeHypR` and `tA q = if k1 q then plusT else zeroT`).
* Numeric fields of `GoodCR`, abstract over an `OConeR`, an event weight `v` and a tree
  position (so they apply at every leaf, lower node and root):
  - leaf: `leaf_junkK` (junk sum `≤ π(s)`, the 7 junk events having the RAW shapes of sector `s`
    in any order, as a multiset), `leaf_muK` (the `colMu` product `≤ μ(s)(A, A')` with
    `leafDoE = ∅` and the last-dirt column sums equal to `vS(LAST s)`), `goodCR_leaf2K` (the
    whole leaf clause of `GoodCR` for `leaf2 l` from these and the four region facts);
  - node with parameters `np2K m f x K wmin`: `meas_numK` (`colMu v measE A ≤ gm A`),
    `fresh_numK` (`colMu v freshE A ≤ gf s A`), `rej_numK` (`Σ_{rejE} v ≤ ρ_step = 7 v(meas)`
    for at most 7 rejecting events each of weight `≤ v(meas)`), `node_numK` (all three).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance
import FTQC.Shared.SharedR
import FTQC.Shared.SharedTwoR
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Steane.SteaneK

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace SteaneK

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns CardForms Steane

/-! ## 1. The weight of an event of a given shape -/

section VShape

variable {S ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1] [DecidableEq Q2]
  [Fintype Ω] {X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 Ω} {w : S → ℝ}

/-- the inner readings carry the numbers of `zeroT` / `plusT`: reading `a` is of kind `k1 a`
(`true` = |+>) and read in sector `sA a` -/
def InnerNums (X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 Ω) (k1 sA : Q1 → Bool) : Prop :=
  (∀ a, X.pi1 a = ((innerN (k1 a)).1 (sA a) : ℝ)) ∧ ∀ a, IsCard (X.mu1 a) ((innerN (k1 a)).2 (sA a))

/-- `InnerNums` from `TreeHypR` and the inner trees `zeroT` / `plusT` -/
theorem innerNums_of {tA : Q1 → NTree (Fin 7)} {phA : Q1 → Phys S (Fin 7)} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG (Fin 7)} {oc : Q2 → OConeR S ι (Fin 7)} {sB : Q2 → Bool} {k1 : Q1 → Bool}
    (hT : X.TreeHypR w tA phA sA tB oc sB) (htA : ∀ q, tA q = if k1 q then plusT else zeroT) :
    InnerNums X k1 sA := by
  refine ⟨fun a => ?_, fun a A => ?_⟩
  · rw [hT.epi1 a, htA a]
    cases k1 a
    · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_pi, Fintype.card_fin]; rfl
    · rw [if_pos rfl, plusT_eq, numsN_pi, Fintype.card_fin]; rfl
  · rw [hT.emu1 a, htA a]
    cases k1 a
    · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_mu, Fintype.card_fin]; rfl
    · rw [if_pos rfl, plusT_eq, numsN_mu, Fintype.card_fin]; rfl

/-- **The weight of an inner event from its shape.** Any event `e` of any program `X` with
weights `10^-6`, `t1 = 1`, inner readings with the numbers of `zeroT`/`plusT`: if `e` has
`sh.1` locations at every coordinate, consumes its readings without repetition, all read in
sector `s`, `sh.2.1` of them of kind |+> and `sh.2.2` of kind |0>, then `v(e) = vS sh s`. -/
theorem v_shape {k1 sA : Q1 → Bool} (hw : ∀ x, w x = 1 / 10 ^ 6) (ht1 : X.t1 = 1)
    (hN : InnerNums X k1 sA) {e : ι} {sh : Shape} {s : Bool} (hnd : (X.anc1 e).Nodup)
    (hloc : ∀ i, (X.Loc1 e i).card = sh.1) (hsec : ∀ a ∈ X.anc1 e, sA a = s)
    (hp : ((X.anc1 e).map k1).count true = sh.2.1)
    (hz : ((X.anc1 e).map k1).count false = sh.2.2) :
    X.v w e = (vS sh s : ℝ) := by
  unfold TwoLevelC.v
  rw [ht1]
  have hw' : ∀ x, w x = ((pQ : ℚ) : ℝ) := fun x => by rw [hw x, ← p_eq]; rfl
  rw [coneW_eq hw' hloc hnd (fun a => (innerN (k1 a)).1 s) (fun a => (innerN (k1 a)).2 s)
    (fun a ha => by rw [hN.1 a, hsec a ha])
    (fun a ha => by have h := hN.2 a; rw [hsec a ha] at h; exact h) 1, Fintype.card_fin]
  have hperm := perm_kinds hp hz
  unfold vS vbar
  congr 1
  rw [show (X.anc1 e).map (fun a => (innerN (k1 a)).1 s) =
      ((X.anc1 e).map k1).map (fun b => (innerN b).1 s) by rw [List.map_map]; rfl,
    show (X.anc1 e).map (fun a => (innerN (k1 a)).2 s) =
      ((X.anc1 e).map k1).map (fun b => (innerN b).2 s) by rw [List.map_map]; rfl]
  exact coneWQ_perm 7 _ pQ (hperm.map _) (hperm.map _) 1

end VShape

/-! ## 2. Numeric fields of `GoodCR` -/

section Num

variable {S ι : Type*} [DecidableEq S] [Fintype S] (oc : OConeR S ι (Fin 7)) {v : ι → ℝ}

/-- a column family with constant column sum `q` has `colMu = powRate q` -/
lemma colMu_const {E : Fin 7 → Finset ι} {q : ℝ} (h : ∀ c, ∑ e ∈ E c, v e = q) (A : Finset (Fin 7)) :
    colMu v E A = powRate q A := by
  unfold colMu powRate
  simp only [h, prod_const]

/-- one event per column -/
lemma sum_singleton_eq {e : ι} {q : ℝ} (h : v e = q) : ∑ e' ∈ ({e} : Finset ι), v e' = q := by
  rw [Finset.sum_singleton, h]

/-- **Leaf junk.** If the junk events of sector `s` at leaf position `p` have the shapes `l s`
(as a multiset: any order) and each has weight `vS` of its shape in sector `s`, the junk sum is
`π(s) = rawSum l s` (with equality). -/
theorem leaf_junkK (l : Bool → List Shape) (p : TPos) (s : Bool) (sh : ι → Shape)
    (hm : (oc.leafJE p s).val.map sh = ((l s : List Shape) : Multiset Shape))
    (hv : ∀ e ∈ oc.leafJE p s, v e = (vS (sh e) s : ℝ)) :
    ∑ e ∈ oc.leafJE p s, v e ≤ (rawSum l s : ℝ) := by
  rw [Finset.sum_congr rfl hv]
  apply le_of_eq
  have hq : ∑ e ∈ oc.leafJE p s, vS (sh e) s = rawSum l s := by
    rw [Finset.sum_eq_multiset_sum, show (fun e => vS (sh e) s) = (fun x => vS x s) ∘ sh from rfl,
      ← Multiset.map_map (fun x => vS x s) sh, hm,
      Multiset.map_coe, Multiset.sum_coe]
    rfl
  rw [← hq]
  push_cast
  rfl

/-- **Leaf column moments.** With no old-dirt events (`leafDoE = ∅`) and last-dirt column sums
`vS(LAST s)`, the product of column moments is at most `μ(s)(A, A') = [A = ∅] vS(LAST s)^|A'|`
(the leaf moment of `leaf2`), with equality. -/
theorem leaf_muK (p : TPos) (s : Bool) (hDo : ∀ c, oc.leafDoE p s c = ∅)
    (hDl : ∀ c, ∑ e ∈ oc.leafDlE p s c, v e = ((vS (lastS s) s : ℚ) : ℝ))
    (A A' : Finset (Fin 7)) :
    colMu v (oc.leafDoE p s) A * colMu v (oc.leafDlE p s) A' ≤
      (if A = ∅ then ((vS (lastS s) s : ℚ) : ℝ) ^ A'.card else 0) := by
  apply le_of_eq
  by_cases hA : A = ∅
  · subst hA
    rw [if_pos rfl, colMu_const hDl]
    unfold colMu powRate
    simp
  · rw [if_neg hA]
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have h0 : colMu v (oc.leafDoE p s) A = 0 := by
      unfold colMu
      exact Finset.prod_eq_zero hc (by rw [hDo c, Finset.sum_empty])
    rw [h0, zero_mul]

/-- **The leaf clause of `GoodCR` for `leaf2 l`** from the shape facts and the four region facts. -/
theorem goodCR_leaf2K (ev : ι → Finset (Finset S)) (reg : ι → Finset S) (l : Bool → List Shape)
    (p : TPos) (sh : Bool → ι → Shape)
    (hm : ∀ s, (oc.leafJE p s).val.map (sh s) = ((l s : List Shape) : Multiset Shape))
    (hv : ∀ s, ∀ e ∈ oc.leafJE p s, v e = (vS (sh s e) s : ℝ))
    (hDo : ∀ s c, oc.leafDoE p s c = ∅)
    (hDl : ∀ s c, ∑ e ∈ oc.leafDlE p s c, v e = ((vS (lastS s) s : ℚ) : ℝ))
    (hJ : ∀ s, ∀ e ∈ oc.leafJE p s, reg e ⊆ oc.leafT p)
    (hL : ∀ s c, ∀ e ∈ oc.leafDlE p s c, reg e ⊆ oc.leafT p ∪ oc.leafL p c)
    (hcol : ∀ s c c', c ≠ c' → Disjoint ((oc.leafDoE p s c).biUnion reg ∪
        (oc.leafDlE p s c).biUnion reg)
        ((oc.leafDoE p s c').biUnion reg ∪ (oc.leafDlE p s c').biUnion reg)) :
    GoodCR oc ev reg v (leaf2 l) p := by
  unfold leaf2
  refine ⟨fun s => leaf_junkK oc l p s (sh s) (hm s) (hv s),
    fun s A A' _ _ => leaf_muK oc p s (hDo s) (hDl s) A A', hJ,
    fun s c e he => by rw [hDo s c] at he; simp at he, hL, hcol⟩

/-- **Measurement moments** at a node with parameters `np2K m f x K wmin`: if every column of
measurement events at `(p, k)` has total weight `vS m x` (e.g. one event of shape `m`), then
`colMu v measE A ≤ gm A` (equality). -/
theorem meas_numK (p : TPos) (k : ℕ) (m : Shape) (f : Bool → Shape) (x : Bool) (K wmin : ℕ)
    (hM : ∀ c, ∑ e ∈ oc.measE p k c, v e = ((vS m x : ℚ) : ℝ)) :
    ∀ A : Finset (Fin 7), A.Nonempty → colMu v (oc.measE p k) A ≤ (np2K m f x K wmin).gm A :=
  fun A _ => le_of_eq (colMu_const hM A)

/-- **Fresh moments**: columns of fresh events of sector `s` of total weight `vS (f s) s`. -/
theorem fresh_numK (p : TPos) (k : ℕ) (m : Shape) (f : Bool → Shape) (x : Bool) (K wmin : ℕ)
    (hF : ∀ s c, ∑ e ∈ oc.freshE p k s c, v e = ((vS (f s) s : ℚ) : ℝ)) :
    ∀ s, ∀ A : Finset (Fin 7), A.Nonempty →
      colMu v (oc.freshE p k s) A ≤ (np2K m f x K wmin).gf s A :=
  fun s A _ => le_of_eq (colMu_const (hF s) A)

/-- **Rejection weight**: at most 7 rejecting events (the measurement events), each of weight
at most `vS m x`, give `Σ_{rejE} v ≤ ρ_step = 7 vS m x`. -/
theorem rej_numK (p : TPos) (k : ℕ) (m : Shape) (f : Bool → Shape) (x : Bool) (K wmin : ℕ)
    (hR : ∀ e ∈ oc.rejE p k, v e ≤ ((vS m x : ℚ) : ℝ)) (hc : (oc.rejE p k).card ≤ 7)
    (h0 : 0 ≤ vS m x) :
    ∑ e ∈ oc.rejE p k, v e ≤ (np2K m f x K wmin).rhoStep := by
  show ∑ e ∈ oc.rejE p k, v e ≤ ((7 * vS m x : ℚ) : ℝ)
  have h0' : (0 : ℝ) ≤ ((vS m x : ℚ) : ℝ) := by exact_mod_cast h0
  calc ∑ e ∈ oc.rejE p k, v e ≤ ∑ _e ∈ oc.rejE p k, ((vS m x : ℚ) : ℝ) := Finset.sum_le_sum hR
    _ = ((oc.rejE p k).card : ℝ) * ((vS m x : ℚ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 7 * ((vS m x : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h0'
    _ = ((7 * vS m x : ℚ) : ℝ) := by push_cast; ring

/-- **The three numeric node conjuncts of `GoodCR`** at `(p, k)` for `np2K m f x K wmin`. -/
theorem node_numK (p : TPos) (k : ℕ) (m : Shape) (f : Bool → Shape) (x : Bool) (K wmin : ℕ)
    (hM : ∀ c, ∑ e ∈ oc.measE p k c, v e = ((vS m x : ℚ) : ℝ))
    (hF : ∀ s c, ∑ e ∈ oc.freshE p k s c, v e = ((vS (f s) s : ℚ) : ℝ))
    (hR : ∀ e ∈ oc.rejE p k, v e ≤ ((vS m x : ℚ) : ℝ)) (hc : (oc.rejE p k).card ≤ 7)
    (h0 : 0 ≤ vS m x) :
    (∀ A : Finset (Fin 7), A.Nonempty → colMu v (oc.measE p k) A ≤ (np2K m f x K wmin).gm A) ∧
    (∀ s, ∀ A : Finset (Fin 7), A.Nonempty →
      colMu v (oc.freshE p k s) A ≤ (np2K m f x K wmin).gf s A) ∧
    (∑ e ∈ oc.rejE p k, v e ≤ (np2K m f x K wmin).rhoStep) :=
  ⟨meas_numK oc p k m f x K wmin hM, fresh_numK oc p k m f x K wmin hF,
    rej_numK oc p k m f x K wmin hR hc h0⟩

end Num

end SteaneK

#print axioms SteaneK.v_shape
#print axioms SteaneK.innerNums_of
#print axioms SteaneK.leaf_junkK
#print axioms SteaneK.leaf_muK
#print axioms SteaneK.goodCR_leaf2K
#print axioms SteaneK.node_numK

end FTQC
