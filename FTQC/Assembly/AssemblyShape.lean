/-
Stage 12, part 5: the shapes of the program's inner events, computed from the model's cones
(with the root `stat` of the delivering tree as `K2loc`/`K2anc`, i.e. the union of the latest
corrections of its 3 attempts): per coordinate the number of locations, and the numbers of |+>
and |0> readings. `pshape k` is a computable function of the program; `prog_loc_card`,
`prog_plus`, `prog_zero` prove that the model's cones have these numbers; `pshape_table`
compares them (by `decide`) with the table `tabK.colEv` of stage 11N.
-/
import Mathlib
import FTQC.Assembly.AssemblyHyp

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

/-! ## 1. The computable shapes -/

/-- the latest-step cone of a root with 3 attempts, per coordinate: locations, |+>, |0> -/
def nSb (s : Bool) : ℕ := 3 * (if s then 2 else 3)
def nPb (s : Bool) : ℕ := if s then 0 else 3
def nZb (_s : Bool) : ℕ := 3

/-- **the shape of program event `k`** (locations per coordinate, |+> readings, |0> readings) -/
def pshape (k : ℕ) : ℕ × ℕ × ℕ :=
  ((ecOf ConeDemo.prog2 k).cls.toFinset.card + ((ecOf ConeDemo.prog2 k).k2.map fun q => nSb q.2).sum,
   ((ecOf ConeDemo.prog2 k).slots.filter fun q => kindP q.1).length +
     ((ecOf ConeDemo.prog2 k).k2.map fun q => nPb q.2).sum,
   ((ecOf ConeDemo.prog2 k).slots.filter fun q => !kindP q.1).length +
     ((ecOf ConeDemo.prog2 k).k2.map fun q => nZb q.2).sum)

/-- **the machine-computed shapes of the eight program events (ops 2..9)** -/
theorem pshape_vals :
    pshape 2 = (12, 4, 3) ∧ pshape 3 = (10, 1, 4) ∧ pshape 4 = (14, 4, 4) ∧
    pshape 5 = (17, 0, 7) ∧ pshape 6 = (16, 5, 4) ∧ pshape 7 = (13, 1, 5) ∧
    pshape 8 = (3, 1, 1) ∧ pshape 9 = (2, 0, 1) := by
  decide

lemma k2_nodup : ∀ k : Fin 10, (ecOf ConeDemo.prog2 k.val).k2.Nodup := by decide

lemma k2_nodup' (k : ℕ) : (ecOf ConeDemo.prog2 k).k2.Nodup := by
  by_cases hk : k < 10
  · exact k2_nodup ⟨k, hk⟩
  · rw [ecOf_big (by omega)]; exact List.nodup_nil

lemma nS_tree (b : Fin 3) (s : Bool) : nS (tree b) s = nSb s := by
  fin_cases b <;> simp [tree, kind2, zero2K, plus2K, nS, np2K, tabK, nSb]
lemma nP_tree (b : Fin 3) (s : Bool) : nP (tree b) s = nPb s := by
  fin_cases b <;> simp [tree, kind2, zero2K, plus2K, nP, np2K, tabK, nPb]
lemma nZ_tree (b : Fin 3) (s : Bool) : nZ (tree b) s = nZb s := by
  fin_cases b <;> simp [tree, kind2, zero2K, plus2K, nZ, np2K, tabK, nZb]

section Run

variable (adv : Finset S → S → V)

/-! ## 2. Locations -/

lemma K2loc_card (q : ℕ × Bool) (c i : Fin 7) : ((M adv).K2loc q c i).card = nSb q.2 := by
  show (((ctx adv (tb q.1)).stat (tree (tb q.1)) []).1 c q.2 i).card = _
  rw [OCtx.stat_L, Finset.card_image_of_injOn, ctx_kind2, statL_card, nS_tree]
  intro o ho o' ho' h
  exact OCtx.embO_injOn (ctx_injT adv (tb q.1)) (Finset.mem_coe.mpr (statL_mem ho).1)
    (Finset.mem_coe.mpr (statL_mem ho').1) h

lemma K2loc_Cov (q : ℕ × Bool) (c i : Fin 7) : Cov (FacAt (tb q.1)) ((M adv).K2loc q c i) :=
  (stat_last adv (tb q.1) c q.2 i).weak fun _ h => FacAt_of_Last h

theorem prog_loc_card (k : ℕ) (c i : Fin 7) :
    ((M adv).Lc (ecOf ConeDemo.prog2 k) c i).card = (pshape k).1 := by
  have hst := prog_static' k
  have hsplit : (M adv).Lc (ecOf ConeDemo.prog2 k) c i =
      (ecOf ConeDemo.prog2 k).cls.toFinset.image (fun κ => embG (.prog κ c i)) ∪
        (ecOf ConeDemo.prog2 k).k2.toFinset.biUnion (fun q => (M adv).K2loc q c i) := by
    ext y
    simp only [Model.Lc, Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rfl
  have hA : Cov (fun g => ∃ κ, g = .prog κ c i)
      ((ecOf ConeDemo.prog2 k).cls.toFinset.image (fun κ => embG (.prog κ c i))) := by
    intro y hy
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_, prog_mem_Univ (hst.1 κ (List.mem_toFinset.mp hκ)), ⟨κ, rfl⟩, rfl⟩
  have hB : Cov (fun g => ∃ b, FacAt b g)
      ((ecOf ConeDemo.prog2 k).k2.toFinset.biUnion (fun q => (M adv).K2loc q c i)) :=
    Cov_biUnion fun q _ => (K2loc_Cov adv q c i).weak fun g h => ⟨_, h⟩
  rw [hsplit, Finset.card_union_of_disjoint (disj_Cov hA hB (by
    rintro g ⟨κ, rfl⟩ ⟨b, y, h⟩; cases h))]
  rw [Finset.card_image_of_injOn (by
    intro κ hκ κ' hκ' h
    have := embG_injOn (prog_mem_Univ (hst.1 κ (List.mem_toFinset.mp hκ)))
      (prog_mem_Univ (hst.1 κ' (List.mem_toFinset.mp hκ'))) h
    simp only [GLoc.prog.injEq] at this
    exact this.1)]
  rw [Finset.card_biUnion (by
    intro q hq q' hq' hne
    have hb : tb q.1 ≠ tb q'.1 := fun h => hne (hst.2.2.2.1 q (List.mem_toFinset.mp hq) q'
      (List.mem_toFinset.mp hq') h)
    exact disj_Cov (K2loc_Cov adv q c i) (K2loc_Cov adv q' c i) (FacAt_disj hb))]
  simp only [K2loc_card]
  rw [List.sum_toFinset _ (k2_nodup' k)]
  rfl

/-! ## 3. Readings -/

lemma K2anc_eq (q : ℕ × Bool) (c : Fin 7) :
    (M adv).K2anc q c = (statR (kind2 (tb q.1)) (tree (tb q.1)) [] c q.2).map (lift (tb q.1)) := by
  show (((ctx adv (tb q.1)).stat (tree (tb q.1)) []).2 c q.2).map (lift (tb q.1)) = _
  rw [OCtx.stat_R]
  rfl

theorem prog_Ac_nodup (k : ℕ) (c : Fin 7) : ((M adv).Ac (ecOf ConeDemo.prog2 k) c).Nodup := by
  have hst := prog_static' k
  show ((ecOf ConeDemo.prog2 k).slots.map (fun q => ((M adv).rd q.1 c, q.2)) ++
    (ecOf ConeDemo.prog2 k).k2.flatMap (fun q => (M adv).K2anc q c)).Nodup
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine hst.2.2.2.2.map fun q q' h => ?_
    simp only [Prod.mk.injEq] at h
    have h1 : q.1 = q'.1 := by
      have := h.1
      change Sum.inl (q.1, c) = Sum.inl (q'.1, c) at this
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact this.1
    exact Prod.ext h1 h.2
  · refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, ?_⟩
    · rw [K2anc_eq]
      exact (statR_nodup _ _ _ _ _).map (lift_injective _)
    · refine List.Pairwise.imp_of_mem (fun {q q'} hq hq' hne => ?_) (k2_nodup' k)
      have hb : tb q.1 ≠ tb q'.1 := fun h => hne (hst.2.2.2.1 q hq q' hq' h)
      intro a ha ha'
      change a ∈ (M adv).K2anc q c at ha
      change a ∈ (M adv).K2anc q' c at ha'
      rw [K2anc_eq] at ha ha'
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x', -, h⟩ := List.mem_map.mp ha'
      simp only [lift, Prod.mk.injEq, Sum.inr.injEq] at h
      exact hb h.1.1.symm
  · intro a ha a' ha' h
    subst h
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', -, ha'⟩ := List.mem_flatMap.mp ha'
    rw [K2anc_eq] at ha'
    obtain ⟨x, -, h⟩ := List.mem_map.mp ha'
    simp only [lift] at h
    cases (Prod.mk.inj h).1

lemma count_map_true {α : Type*} (L : List α) (f : α → Bool) :
    (L.map f).count true = L.countP f := by
  rw [List.count_eq_countP, List.countP_map]
  congr 1
  funext a
  cases h : f a <;> simp [Function.comp, h]

lemma count_map_false {α : Type*} (L : List α) (f : α → Bool) :
    (L.map f).count false = L.countP (fun a => !f a) := by
  rw [List.count_eq_countP, List.countP_map]
  congr 1
  funext a
  cases h : f a <;> simp [Function.comp, h]

theorem prog_plus (k : ℕ) (c : Fin 7) :
    (((X adv).anc1 (.inl (k, c))).map fun a => kindG a.1).count true = (pshape k).2.1 := by
  rw [X_anc1_inl, (prog_Ac_nodup adv k c).dedup, count_map_true]
  show ((ecOf ConeDemo.prog2 k).slots.map (fun q => ((M adv).rd q.1 c, q.2)) ++
    (ecOf ConeDemo.prog2 k).k2.flatMap (fun q => (M adv).K2anc q c)).countP _ = _
  rw [List.countP_append, List.countP_map, List.countP_flatMap, List.countP_eq_length_filter]
  congr 1
  rw [Function.comp_def]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [K2anc_eq, List.countP_map, List.countP_eq_length_filter, ← nP_tree (tb q.1) q.2]
  · rw [← statR_plus (kind2 (tb q.1)) (tree (tb q.1)) [] c q.2]
    rfl

theorem prog_zero (k : ℕ) (c : Fin 7) :
    (((X adv).anc1 (.inl (k, c))).map fun a => kindG a.1).count false = (pshape k).2.2 := by
  rw [X_anc1_inl, (prog_Ac_nodup adv k c).dedup, count_map_false]
  show ((ecOf ConeDemo.prog2 k).slots.map (fun q => ((M adv).rd q.1 c, q.2)) ++
    (ecOf ConeDemo.prog2 k).k2.flatMap (fun q => (M adv).K2anc q c)).countP _ = _
  rw [List.countP_append, List.countP_map, List.countP_flatMap, List.countP_eq_length_filter]
  congr 1
  rw [Function.comp_def]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [K2anc_eq, List.countP_map, List.countP_eq_length_filter, ← nZ_tree (tb q.1) q.2]
  · rw [← statR_zero (kind2 (tb q.1)) (tree (tb q.1)) [] c q.2]
    rfl

end Run

end Assembly

#print axioms Assembly.pshape_vals
#print axioms Assembly.prog_loc_card
#print axioms Assembly.prog_plus
#print axioms Assembly.prog_zero

end FTQC
