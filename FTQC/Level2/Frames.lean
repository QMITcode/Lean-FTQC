/-
# Level 2, part 1: locality of Pauli propagation

`restrictP Q v` keeps the X and Z parts of `v` on the qubits `Q` and zeroes the rest.

* `fwd_restrict_out`: an operation whose qubits avoid `Q` does not change the restriction to `Q`.
* `fwd_restrict_in`: an operation whose qubits lie in `Q` commutes with the restriction.
* `propPat_restrict`: along a list of operations, each inside `Q` or avoiding it, the restriction
  of the propagated pattern is the propagation, through the operations inside `Q`, of the
  restriction. This is what makes a gadget's frame depend only on its own operations.
-/
import FTQC.Quantum.DP

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- restriction of a pair of patterns to the qubits `Q` -/
def restrictP (Q : Finset (Fin n)) (v : Pat n × Pat n) : Pat n × Pat n :=
  (proj Q v.1, proj Q v.2)

/-- every qubit of the operation lies in `Q` -/
def Op.Inside (op : Op n) (Q : Finset (Fin n)) : Prop := ∀ q ∈ op.qubits, q ∈ Q

/-- no qubit of the operation lies in `Q` -/
def Op.Outside (op : Op n) (Q : Finset (Fin n)) : Prop := ∀ q ∈ op.qubits, q ∉ Q

lemma proj_update_out {Q : Finset (Fin n)} {q : Fin n} (hq : q ∉ Q) (x : Pat n) (v : ZMod 2) :
    proj Q (Function.update x q v) = proj Q x := by
  funext i
  by_cases hi : i ∈ Q
  · have : i ≠ q := fun h => hq (h ▸ hi)
    simp [proj, hi, Function.update_of_ne this]
  · simp [proj, hi]

lemma proj_add_single_out {Q : Finset (Fin n)} {q : Fin n} (hq : q ∉ Q) (x : Pat n) (c : ZMod 2) :
    proj Q (x + c • single q) = proj Q x := by
  funext i
  by_cases hi : i ∈ Q
  · have : q ≠ i := fun h => hq (h ▸ hi)
    simp [proj, hi, single, Pi.single_apply, Ne.symm this]
  · simp [proj, hi]

lemma fwd_restrict_out (op : Op n) (Q : Finset (Fin n)) (h : op.Outside Q) (v : Pat n × Pat n) :
    restrictP Q (op.fwd v) = restrictP Q v := by
  cases op with
  | cx c t =>
    have hc : c ∉ Q := h c (by simp [Op.qubits])
    have ht : t ∉ Q := h t (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz, proj_add_single_out ht, proj_add_single_out hc]
  | prepX q =>
    have hq : q ∉ Q := h q (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz, proj_update_out hq]
  | measX q =>
    have hq : q ∉ Q := h q (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz, proj_update_out hq]
  | _ => rfl

lemma proj_proj (Q : Finset (Fin n)) (x : Pat n) : proj Q (proj Q x) = proj Q x := by
  funext i; by_cases hi : i ∈ Q <;> simp [proj, hi]

lemma proj_apply_in {Q : Finset (Fin n)} {q : Fin n} (hq : q ∈ Q) (x : Pat n) :
    proj Q x q = x q := by simp [proj, hq]

lemma fwd_restrict_in (op : Op n) (Q : Finset (Fin n)) (h : op.Inside Q) (v : Pat n × Pat n) :
    restrictP Q (op.fwd v) = restrictP Q (op.fwd (restrictP Q v)) := by
  cases op with
  | cx c t =>
    have hc : c ∈ Q := h c (by simp [Op.qubits])
    have ht : t ∈ Q := h t (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz]
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i ∈ Q <;>
      simp [proj, hi, hc, ht, Pi.add_apply]
  | prepX q =>
    have hq : q ∈ Q := h q (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz]
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hiq : i = q
    · subst hiq; simp [proj, hq]
    · by_cases hi : i ∈ Q <;> simp [proj, hi, Function.update_of_ne hiq]
    · subst hiq; simp [proj, hq]
    · by_cases hi : i ∈ Q <;> simp [proj, hi, Function.update_of_ne hiq]
  | measX q =>
    have hq : q ∈ Q := h q (by simp [Op.qubits])
    simp only [restrictP, Op.fwd, Op.fx, Op.fz]
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hiq : i = q
    · subst hiq; simp [proj, hq]
    · by_cases hi : i ∈ Q <;> simp [proj, hi, Function.update_of_ne hiq]
    · subst hiq; simp [proj, hq]
    · by_cases hi : i ∈ Q <;> simp [proj, hi, Function.update_of_ne hiq]
  | prepZ q => simp [restrictP, Op.fwd, Op.fx, Op.fz, proj_proj]
  | idle q => simp [restrictP, Op.fwd, Op.fx, Op.fz, proj_proj]
  | measZ q => simp [restrictP, Op.fwd, Op.fx, Op.fz, proj_proj]

/-- the operations of a list that lie inside `Q` -/
def insideOps (Q : Finset (Fin n)) (ops : List (Op n)) : List (Op n) :=
  ops.filter fun op => op.qubits.all fun q => decide (q ∈ Q)

lemma inside_of_all {op : Op n} {Q : Finset (Fin n)}
    (h : (op.qubits.all fun q => decide (q ∈ Q)) = true) : op.Inside Q := by
  intro q hq; simpa using (List.all_eq_true.mp h) q hq

lemma restrictP_idem (Q : Finset (Fin n)) (v : Pat n × Pat n) :
    restrictP Q (restrictP Q v) = restrictP Q v := by
  simp [restrictP, proj_proj]

lemma insideOps_inside (Q : Finset (Fin n)) (ops : List (Op n)) :
    ∀ op ∈ insideOps Q ops, op.Inside Q := by
  intro op h
  simp only [insideOps, List.mem_filter] at h
  exact inside_of_all h.2

lemma propPat_restrict_inside (Q : Finset (Fin n)) (ops : List (Op n))
    (hops : ∀ op ∈ ops, op.Inside Q) (w : Pat n × Pat n) :
    restrictP Q (propPat ops w) = restrictP Q (propPat ops (restrictP Q w)) := by
  induction ops generalizing w with
  | nil => simp [propPat, restrictP_idem]
  | cons op ops ih =>
    have hrest : ∀ op' ∈ ops, op'.Inside Q := fun op' h => hops op' (by simp [h])
    rw [propPat_cons, propPat_cons, ih hrest, ih hrest (op.fwd (restrictP Q w)),
      ← fwd_restrict_in op Q (hops op (by simp)) w]

/-- **Locality of propagation.** -/
theorem propPat_restrict (Q : Finset (Fin n)) (ops : List (Op n))
    (hops : ∀ op ∈ ops, op.Inside Q ∨ op.Outside Q) (v : Pat n × Pat n) :
    restrictP Q (propPat ops v) = restrictP Q (propPat (insideOps Q ops) (restrictP Q v)) := by
  induction ops generalizing v with
  | nil => simp [propPat, insideOps, restrictP_idem]
  | cons op ops ih =>
    have hrest : ∀ op' ∈ ops, op'.Inside Q ∨ op'.Outside Q := fun op' h => hops op' (by simp [h])
    by_cases hall : (op.qubits.all fun q => decide (q ∈ Q)) = true
    · have hin := inside_of_all hall
      have hc : insideOps Q (op :: ops) = op :: insideOps Q ops := by
        simp only [insideOps]; exact List.filter_cons_of_pos hall
      rw [hc, propPat_cons, propPat_cons, ih hrest,
        propPat_restrict_inside Q _ (insideOps_inside Q ops) (op.fwd (restrictP Q v)),
        ← fwd_restrict_in op Q hin v]
    · have hout : op.Outside Q := by
        rcases hops op (by simp) with hin | hout
        · exact absurd (by rw [List.all_eq_true]; intro q hq; simpa using hin q hq) hall
        · exact hout
      have hc : insideOps Q (op :: ops) = insideOps Q ops := by
        simp only [insideOps]; exact List.filter_cons_of_neg hall
      rw [hc, propPat_cons, ih hrest, fwd_restrict_out op Q hout v]

end Q

end FTQC
