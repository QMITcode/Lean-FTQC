/-
# Level 2: local corrected frames

* `KprocFrom_shift`: adding to the start a pattern whose plain propagation has zero parity on every
  key row read by the steps changes no correction; the corrected frame shifts by the plain
  propagation.
* `mK`: the local corrected frame of a location type on bitmasks; `mK_sound`: it is `KprocFrom`
  of the local circuit and local steps.
-/
import FTQC.Level2.BridgeConc

namespace FTQC

namespace Q

namespace L2

open Finset

/-! ## Key-silent patterns -/

section Shift

variable {m : ℕ}

/-- plain propagation through the first `t` ticks -/
def plainT (Cl : Circuit m) (t : ℕ) (w : Pat m × Pat m) : Pat m × Pat m :=
  propPat ((Cl.ticks.take t).flatten) w

lemma plainT_succ (Cl : Circuit m) (t : ℕ) (w : Pat m × Pat m) :
    plainT Cl (t + 1) w = propPat (tickOps Cl t) (plainT Cl t w) := by
  unfold plainT tickOps
  by_cases ht : t < Cl.ticks.length
  · rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatten_append,
      propPat, List.foldl_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some]
    simp [propPat]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

lemma keyN_add (s : GStep) (x y : Pat m) (hy : ∀ r ∈ s.keys, dot (rowP r) y = 0) :
    keyN s (x + y) = keyN s x := by
  unfold keyN
  generalize s.keys = l at hy
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldr_cons, List.foldr_cons, dot_add_right, hy r (by simp), add_zero,
      ih fun r' h => hy r' (by simp [h])]

lemma corrAt_add (gs : List GStep) (t : ℕ) (K w : Pat m × Pat m)
    (hw : ∀ s ∈ gs, s.tick = t → ∀ r ∈ s.keys, dot (rowP r) w.1 = 0) :
    corrAt gs t (K + w) = corrAt gs t K := by
  unfold corrAt
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [List.mem_filter, beq_iff_eq] at hs
  rw [Prod.fst_add, keyN_add s _ _ (hw s hs.1 hs.2)]

/-- **Key-silent patterns shift the corrected frame.** -/
theorem KprocFrom_shift (Cl : Circuit m) (ls : List GStep) (ins : ℕ → Pat m × Pat m)
    (v0 w : Pat m × Pat m)
    (hw : ∀ s ∈ ls, ∀ r ∈ s.keys, dot (rowP r) (plainT Cl (s.tick + 1) w).1 = 0) :
    ∀ t, KprocFrom Cl ls ins (v0 + w) t = KprocFrom Cl ls ins v0 t + plainT Cl t w := by
  intro t
  induction t with
  | zero => simp [KprocFrom, plainT, propPat]
  | succ t ih =>
    simp only [KprocFrom]
    rw [ih, propPat_add, ← plainT_succ]
    have e : propPat (tickOps Cl t) (KprocFrom Cl ls ins v0 t) + plainT Cl (t + 1) w + ins t =
        (propPat (tickOps Cl t) (KprocFrom Cl ls ins v0 t) + ins t) + plainT Cl (t + 1) w := by
      abel
    rw [e, corrAt_add ls t _ _ (fun s hs hst r hr => by rw [← hst]; exact hw s hs r hr)]
    abel

end Shift

end L2

end Q

end FTQC
