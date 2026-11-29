/-
# Level 2: telescoping the decoded cuts into level-1 insertions

Given any sequence of level-1 pattern pairs `cut t` (at level 2: the decoded blocks of the
corrected frame at the start of macro step `t`), define the level-1 insertion at the location
`(t, i)` as the change of `cut` across tick `t` on that location's qubits, beyond the ideal
push. If `cut` starts at `0` and does not change on qubits that have no location in tick `t`,
then the level-1 plain frame with these insertions is `cut` at every tick (`telescope`).
-/
import FTQC.Level2.Stable

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n : ℕ}

/-- the qubits of location `i` of tick `t` -/
def qset (C : Circuit n) (t i : ℕ) : Finset (Fin n) :=
  (((seg C t)[i]?).map fun op => op.qubits.toFinset).getD ∅

/-- the change of the cuts across tick `t`, beyond the ideal push -/
def dcut (C : Circuit n) (cut : ℕ → Pat n × Pat n) (t : ℕ) : Pat n × Pat n :=
  cut (t + 1) + propPat (tickOps C t) (cut t)

/-- the level-1 insertions defined by the cuts -/
noncomputable def deltaOf (C : Circuit n) (cut : ℕ → Pat n × Pat n) (k : ℕ) : Pat n × Pat n :=
  ∑ t ∈ Finset.range C.ticks.length, ∑ i ∈ Finset.range (seg C t).length,
    if k = segOff C t + i then restrictP (qset C t i) (dcut C cut t) else 0

lemma segOff_inj (C : Circuit n) {t t' i i' : ℕ} (hi : i < (seg C t).length)
    (hi' : i' < (seg C t').length) (h : segOff C t + i = segOff C t' + i') : t = t' ∧ i = i' := by
  rcases Nat.lt_trichotomy t t' with hl | he | hg
  · have := segOff_mono C (show t + 1 ≤ t' by omega)
    simp only [segOff] at this; omega
  · subst he; exact ⟨rfl, by omega⟩
  · have := segOff_mono C (show t' + 1 ≤ t by omega)
    simp only [segOff] at this; omega

lemma deltaOf_at (C : Circuit n) (cut : ℕ → Pat n × Pat n) (t i : ℕ) (ht : t < C.ticks.length)
    (hi : i < (seg C t).length) :
    deltaOf C cut (segOff C t + i) = restrictP (qset C t i) (dcut C cut t) := by
  unfold deltaOf
  rw [Finset.sum_eq_single t, Finset.sum_eq_single i]
  · simp
  · intro i' hi' hne
    rw [if_neg]; intro h
    exact hne (segOff_inj C hi (Finset.mem_range.mp hi') h).2.symm
  · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · intro t' ht' hne
    refine Finset.sum_eq_zero fun i' hi' => ?_
    rw [if_neg]; intro h
    exact hne (segOff_inj C hi (Finset.mem_range.mp hi') h).1.symm
  · intro h; exact absurd (Finset.mem_range.mpr ht) h

lemma restrictP_add (A : Finset (Fin n)) (u v : Pat n × Pat n) :
    restrictP A (u + v) = restrictP A u + restrictP A v := by
  simp only [restrictP]
  refine Prod.ext ?_ ?_ <;> funext q <;> by_cases h : q ∈ A <;> simp [proj, h]

/-- restricting to the parts of a disjoint union adds up to restricting to the union -/
lemma sum_restrict (C : Circuit n) (hV : C.Valid) (t : ℕ) (ht : t < C.ticks.length)
    (v : Pat n × Pat n) :
    ∑ i ∈ Finset.range (seg C t).length, restrictP (qset C t i) v =
      restrictP (((seg C t).flatMap Op.qubits).toFinset) v := by
  have hnd := seg_nodup C hV t ht
  generalize hs : seg C t = L at hnd
  have hq : ∀ i, qset C t i = ((L[i]?).map fun op => op.qubits.toFinset).getD ∅ := by
    intro i; simp [qset, hs]
  simp only [hq]
  clear hq hs
  induction L with
  | nil => simp [restrictP, proj]; rfl
  | cons op L ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [ih (by rw [List.flatMap_cons] at hnd; exact (List.nodup_append.mp hnd).2.1)]
    simp only [restrictP]
    refine Prod.ext ?_ ?_ <;> funext q <;>
    by_cases h1 : q ∈ op.qubits <;> by_cases h2 : q ∈ L.flatMap Op.qubits <;>
      simp [proj, h1, h2, List.flatMap_cons]
    all_goals
      rw [List.flatMap_cons] at hnd
      exact absurd (List.nodup_append.mp hnd).2.2 (fun hd => hd q h1 q h2 rfl)

/-- **Telescoping.** -/
theorem telescope (C : Circuit n) (hV : C.Valid) (cut : ℕ → Pat n × Pat n) (h0 : cut 0 = 0)
    (hstay : ∀ t < C.ticks.length, ∀ q : Fin n, (∀ op ∈ seg C t, q ∉ op.qubits) →
      (cut (t + 1)).1 q = (cut t).1 q ∧ (cut (t + 1)).2 q = (cut t).2 q) :
    ∀ t ≤ C.ticks.length, Kproc C [] (insT C (deltaOf C cut)) t = cut t := by
  intro t ht
  induction t with
  | zero => rw [h0]; rfl
  | succ t ih =>
    have hlt : t < C.ticks.length := by omega
    rw [Kproc_nil_succ, ih (by omega)]
    have hins : insT C (deltaOf C cut) t = dcut C cut t := by
      unfold insT
      rw [Finset.sum_congr rfl (fun i hi => deltaOf_at C cut t i hlt (Finset.mem_range.mp hi)),
        sum_restrict C hV t hlt]
      simp only [restrictP]
      refine Prod.ext ?_ ?_ <;> funext q <;> simp only [proj]
      · split_ifs with hq
        · rfl
        · have hout : ∀ op ∈ seg C t, q ∉ op.qubits := by
            intro op hop hqo
            exact hq (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨op, hop, hqo⟩))
          have hops : ∀ op ∈ tickOps C t, q ∉ op.qubits :=
            fun op h => hout op (List.mem_append_left _ h)
          obtain ⟨s1, _⟩ := hstay t hlt q hout
          obtain ⟨p1, _⟩ := propPat_avoid _ q hops (cut t)
          simp only [dcut, Prod.fst_add, Pi.add_apply, p1, s1, z2_add_self]
      · split_ifs with hq
        · rfl
        · have hout : ∀ op ∈ seg C t, q ∉ op.qubits := by
            intro op hop hqo
            exact hq (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨op, hop, hqo⟩))
          have hops : ∀ op ∈ tickOps C t, q ∉ op.qubits :=
            fun op h => hout op (List.mem_append_left _ h)
          obtain ⟨_, s2⟩ := hstay t hlt q hout
          obtain ⟨_, p2⟩ := propPat_avoid _ q hops (cut t)
          simp only [dcut, Prod.snd_add, Pi.add_apply, p2, s2, z2_add_self]
    rw [hins]
    simp only [dcut]
    rw [← add_assoc, add_comm (propPat _ _), add_assoc, show propPat (tickOps C t) (cut t) +
      propPat (tickOps C t) (cut t) = 0 by ext q <;> simp [z2_add_self], add_zero]

end L2

end Q

end FTQC
