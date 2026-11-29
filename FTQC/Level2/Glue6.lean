/-
# Level 2: pulled insertions on a window, and composed pulls

* `pulled_zero_gen`: over a window of ticks where every location is inside or outside the image of
  a map, if no inside location carries an insertion, the pulled insertions vanish.
* `pull_comp`: pulling back along a map and then along a local map is pulling back along the
  composed map.
-/
import FTQC.Level2.Glue4

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

/-- location `k` lies in the window of ticks `a, …, a + b - 1` inside the set `S` -/
def inWin (C : Circuit N) (a b : ℕ) (S : ℕ → Finset (Fin N)) (k : ℕ) : Prop :=
  ∃ j < b, ∃ r, ∃ hr : r < (seg C (a + j)).length,
    k = segOff C (a + j) + r ∧ ((seg C (a + j))[r]).Inside (S j)

/-- **No fault in a window: the pulled insertions vanish.** -/
theorem pulled_zero_gen {m : ℕ} (C : Circuit N) (Fs : Finset (Loc C))
    (σ : ℕ → Pat N × Pat N) (hσ : Allowed C Fs σ) (a b : ℕ) (hab : a + b ≤ C.ticks.length)
    (mp : List ℕ) (S : ℕ → Finset (Fin N)) (hS : ∀ j < b, S j = img mp m)
    (hio : ∀ j < b, ∀ op ∈ seg C (a + j), op.Inside (S j) ∨ op.Outside (S j))
    (hF : ∀ ℓ ∈ Fs, ¬ inWin C a b S ℓ.val) (j : ℕ) (hj : j < b) :
    pullP mp m (insT C σ (a + j)) = 0 := by
  have hs : a + j < C.ticks.length := by omega
  unfold insT
  rw [pullP_fsum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrl := Finset.mem_range.mp hr
  obtain ⟨hk, hget⟩ := loc_index C _ r hs hrl
  rcases hio j hj _ (List.getElem_mem hrl) with hin | hout
  · have hnot : (⟨segOff C (a + j) + r, hk⟩ : Loc C) ∉ Fs := fun hm =>
      hF _ hm ⟨j, hj, r, hrl, rfl, hin⟩
    rw [(hσ _).1 hk hnot, pullP_zero]
  · have hsupp := (hσ _).2.2 hk
    rw [hget] at hsupp
    rw [hS j hj] at hout
    exact pull_supp_out _ _ _ hsupp fun q hq => hout q (List.mem_toFinset.mp hq)

/-- the composition of a local map `mp2` (into `m1` local qubits) with a map `mp1` -/
def compMap (mp1 mp2 : List ℕ) : List ℕ := mp2.map fun i => mp1.getD i 0

lemma pull_comp {m1 m2 : ℕ} [NeZero m1] (mp1 mp2 : List ℕ) (hl : m2 ≤ mp2.length)
    (h2 : ∀ i < m2, mp2.getD i 0 < m1) (v : Pat N × Pat N) :
    pullP (N := m1) mp2 m2 (pullP mp1 m1 v) = pullP (compMap mp1 mp2) m2 v := by
  have hg : ∀ i : Fin m2, (gat mp1 (gat (N := m1) mp2 i.val).val : Fin N) =
      gat (compMap mp1 mp2) i.val := by
    intro i
    have hlt := h2 i.val i.isLt
    simp only [gat, compMap, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
    congr 1
    have hi : i.val < mp2.length := lt_of_lt_of_le i.isLt hl
    have e1 : mp2.getD i.val 0 = mp2[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have e2 : (mp2.map fun i => mp1.getD i 0).getD i.val 0 = mp1.getD mp2[i.val] 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    rw [e1, e2, List.getD_eq_getElem?_getD]
  simp only [pullP]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp only [hg]

/-! ## Inside and outside sub-images -/

lemma gat_comp {N m1 : ℕ} [NeZero N] [NeZero m1] (mp1 mp2 : List ℕ) (k : ℕ) (hl : k ≤ mp2.length)
    (h2 : ∀ i < k, mp2.getD i 0 < m1) (i : ℕ) (hi : i < k) :
    (gat mp1 (gat (N := m1) mp2 i).val : Fin N) = gat (compMap mp1 mp2) i := by
  have hlt := h2 i hi
  have hil : i < mp2.length := lt_of_lt_of_le hi hl
  simp only [gat, compMap, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  congr 1
  have e1 : mp2.getD i 0 = mp2[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
  have e2 : (mp2.map fun i => mp1.getD i 0).getD i 0 = mp1.getD mp2[i] 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil]; rfl
  rw [e1, e2, List.getD_eq_getElem?_getD]

lemma place_inside {N m1 : ℕ} [NeZero N] [NeZero m1] (mp1 mp2 : List ℕ) (k : ℕ)
    (hl : k ≤ mp2.length) (h2 : ∀ i < k, mp2.getD i 0 < m1) (x : Op m1)
    (hx : x.Inside (img (N := m1) mp2 k)) :
    (placeOp (N := N) mp1 x).Inside (img (compMap mp1 mp2) k) := by
  intro q hq
  have hpq : ∀ a : Fin m1, a ∈ x.qubits → (gat mp1 a.val : Fin N) ∈ img (compMap mp1 mp2) k := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hx a ha)
    rw [gat_comp mp1 mp2 k hl h2 i.val i.isLt]
    exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  cases x <;> simp only [placeOp, Op.qubits, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hq <;>
    first
    | (rw [hq]; exact hpq _ (by simp [Op.qubits]))
    | (rcases hq with rfl | rfl <;> exact hpq _ (by simp [Op.qubits]))

lemma place_outside {N m1 : ℕ} [NeZero N] [NeZero m1] (mp1 mp2 : List ℕ) (k : ℕ)
    (hl : k ≤ mp2.length) (h2 : ∀ i < k, mp2.getD i 0 < m1) (hinj : InjOn (N := N) mp1 m1)
    (x : Op m1) (hx : x.Outside (img (N := m1) mp2 k)) :
    (placeOp (N := N) mp1 x).Outside (img (compMap mp1 mp2) k) := by
  have hpq : ∀ a : Fin m1, a ∈ x.qubits → (gat mp1 a.val : Fin N) ∉ img (compMap mp1 mp2) k := by
    intro a ha hin
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hin
    rw [← gat_comp mp1 mp2 k hl h2 i.val i.isLt] at he
    have hlt := h2 i.val i.isLt
    have := hinj ⟨(gat (N := m1) mp2 i.val).val, (gat (N := m1) mp2 i.val).isLt⟩ a he
    apply hx a ha
    rw [← show (⟨(gat (N := m1) mp2 i.val).val, (gat (N := m1) mp2 i.val).isLt⟩ : Fin m1) = a from this]
    exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩
  intro q hq
  cases x <;> simp only [placeOp, Op.qubits, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hq <;>
    first
    | (rw [hq]; exact hpq _ (by simp [Op.qubits]))
    | (rcases hq with rfl | rfl <;> exact hpq _ (by simp [Op.qubits]))

end L2

end Q

end FTQC
