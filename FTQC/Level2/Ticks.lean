/-
# Level 2, part 3: frames of disjoint operations

Within a tick the operations act on distinct qubits. For a list of such operations, each
followed by an insertion supported on its own qubits, the propagated frame is the frame pushed
through all operations plus the sum of the insertions (`frameL_disjoint`). This is what lets the
level-2 frame be computed tick by tick and gadget by gadget, whatever the order of the
operations inside a tick.

`frameL` is the list version of `frame`: push `v` through `ops`, adding `ins i` after the `i`-th
operation. `frame_eq_frameL` identifies it with `frame` on a circuit's location list.
-/
import FTQC.Level2.Frames

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- push `v` through `ops`, adding `ins i` after operation `i` -/
def frameL : List (Op n) → (ℕ → Pat n × Pat n) → Pat n × Pat n → Pat n × Pat n
  | [], _, v => v
  | op :: ops, ins, v => frameL ops (fun i => ins (i + 1)) (ins 0 + op.fwd v)

lemma frameL_append (A B : List (Op n)) (ins : ℕ → Pat n × Pat n) (v : Pat n × Pat n) :
    frameL (A ++ B) ins v = frameL B (fun i => ins (A.length + i)) (frameL A ins v) := by
  induction A generalizing ins v with
  | nil => simp [frameL]
  | cons op A ih =>
    simp only [List.cons_append, frameL, List.length_cons]
    rw [ih]
    congr 1; funext i; congr 1; omega

/-- the frame of a circuit is the list frame of its locations -/
lemma frame_eq_frameL_aux (L : List (Op n)) (C : Circuit n) (hL : C.locs = L)
    (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) (k : ℕ) (hk : k ≤ L.length) :
    frame C σ f0 k = frameL (L.take k) σ f0 := by
  subst hL
  induction k with
  | zero => simp [frame, frameL]
  | succ k ih =>
    have hlt : k < C.locs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, frameL_append,
      ← ih (by omega)]
    simp only [frame, hlt, dif_pos, frameL, List.length_take]
    rw [Nat.min_eq_left hlt.le, add_zero]; rfl

theorem frame_eq_frameL (C : Circuit n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) :
    frame C σ f0 C.locs.length = frameL C.locs σ f0 := by
  rw [frame_eq_frameL_aux C.locs C rfl σ f0 _ le_rfl, List.take_of_length_le le_rfl]

/-- the support of a pair of patterns lies in `A` -/
def SuppIn (A : Finset (Fin n)) (v : Pat n × Pat n) : Prop :=
  v.1 ∈ supported A ∧ v.2 ∈ supported A

lemma fwd_of_supp_out (op : Op n) (v : Pat n × Pat n) (A : Finset (Fin n))
    (hv : SuppIn A v) (hdis : ∀ q ∈ op.qubits, q ∉ A) : op.fwd v = v := by
  obtain ⟨h1, h2⟩ := hv
  simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
  cases op with
  | cx c t =>
    have hc := h1 c (hdis c (by simp [Op.qubits]))
    have ht := h2 t (hdis t (by simp [Op.qubits]))
    simp [Op.fwd, Op.fx, Op.fz, hc, ht]
  | prepX q =>
    have hq1 := h1 q (hdis q (by simp [Op.qubits]))
    have hq2 := h2 q (hdis q (by simp [Op.qubits]))
    simp only [Op.fwd, Op.fx, Op.fz]
    refine Prod.ext ?_ ?_ <;> simp [hq1, hq2]
  | measX q =>
    have hq1 := h1 q (hdis q (by simp [Op.qubits]))
    have hq2 := h2 q (hdis q (by simp [Op.qubits]))
    simp only [Op.fwd, Op.fx, Op.fz]
    refine Prod.ext ?_ ?_ <;> simp [hq1, hq2]
  | _ => rfl

/-- push through a list of operations without insertions -/
def pushL (ops : List (Op n)) (v : Pat n × Pat n) : Pat n × Pat n := propPat ops v

lemma frameL_zero_ins (ops : List (Op n)) (v : Pat n × Pat n) :
    frameL ops (fun _ => 0) v = propPat ops v := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih => simp only [frameL, zero_add]; exact ih _

lemma frameL_add (ops : List (Op n)) (ins ins' : ℕ → Pat n × Pat n) (v v' : Pat n × Pat n) :
    frameL ops (ins + ins') (v + v') = frameL ops ins v + frameL ops ins' v' := by
  induction ops generalizing ins ins' v v' with
  | nil => rfl
  | cons op ops ih =>
    simp only [frameL, Pi.add_apply]
    rw [Op.fwd_add, show ins 0 + ins' 0 + (op.fwd v + op.fwd v') =
      (ins 0 + op.fwd v) + (ins' 0 + op.fwd v') by abel]
    exact ih (fun i => ins (i + 1)) (fun i => ins' (i + 1)) _ _

/-- **Frames of disjoint operations.** If the operations act on pairwise distinct qubits and each
insertion is supported on its own operation's qubits, the frame is the push of `v` through all
operations plus the sum of the insertions. -/
theorem frameL_disjoint (ops : List (Op n)) (hnd : (ops.flatMap Op.qubits).Nodup)
    (ins : ℕ → Pat n × Pat n)
    (hins : ∀ i (h : i < ops.length), SuppIn (ops.get ⟨i, h⟩).qubits.toFinset (ins i))
    (v : Pat n × Pat n) :
    frameL ops ins v = propPat ops v + ∑ i ∈ Finset.range ops.length, ins i := by
  induction ops generalizing ins v with
  | nil => simp [frameL, propPat]
  | cons op ops ih =>
    simp only [frameL, List.length_cons]
    have hnd' : (ops.flatMap Op.qubits).Nodup := by
      simp only [List.flatMap_cons] at hnd; exact (List.nodup_append.mp hnd).2.1
    have hdisj : ∀ op' ∈ ops, ∀ q ∈ op'.qubits, q ∉ op.qubits.toFinset := by
      intro op' hop' q hq hq'
      simp only [List.flatMap_cons] at hnd
      have := (List.nodup_append.mp hnd).2.2
      exact this q (by simpa using hq') q (List.mem_flatMap.mpr ⟨op', hop', hq⟩) rfl
    rw [ih hnd' (fun i => ins (i + 1)) (fun i h => hins (i + 1) (by simp; omega))]
    -- the first insertion passes unchanged through the later operations
    have hpass : ∀ (L : List (Op n)), (∀ op' ∈ L, ∀ q ∈ op'.qubits, q ∉ op.qubits.toFinset) →
        propPat L (ins 0) = ins 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons o L ihL =>
        rw [propPat_cons, fwd_of_supp_out o (ins 0) _ (hins 0 (by simp))
          (hL o (by simp)), ihL (fun o' h => hL o' (by simp [h]))]
    rw [show ins 0 + op.fwd v = op.fwd v + ins 0 by abel]
    have := propPat_add ops (op.fwd v) (ins 0)
    rw [this, hpass ops hdisj, propPat_cons, Finset.sum_range_succ']
    abel

end Q

end FTQC
