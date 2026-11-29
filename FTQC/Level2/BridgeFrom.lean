/-
# Level 2: the bridge from any start

* `bridgeFrom`: `bridge` for a corrected frame started from any frame.
* `KprocFrom_congr`: the frame after `t` ticks reads only the insertions before `t`.
-/
import FTQC.Level2.Bridge

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

/-- **The bridge, from any start.** -/
theorem bridgeFrom {m : ℕ} [NeZero m] (C : Circuit N) (gs : List GStep) (ins : ℕ → Pat N × Pat N)
    (v0 : Pat N × Pat N) (Cl : Circuit m) (ls : List GStep) (mp : List ℕ) (hg : GoodMap (N := N) mp m)
    (hls : ∀ s ∈ ls, StepOK m s) (hgt : ∀ s ∈ gs, s.target.length = 7) (a b : ℕ)
    (hB1 : ∀ j < b, ∀ op ∈ tickOps C (a + j), op.Inside (img mp m) ∨ op.Outside (img mp m))
    (hB2 : ∀ j < b, insideOps (img mp m) (tickOps C (a + j)) = (tickOps Cl j).map (placeOp mp))
    (hB3 : ∀ j < b, ((gs.filter fun s => s.tick == a + j).filter (meets mp m)) =
      (ls.filter fun s => s.tick == j).map (placeStep mp a)) :
    ∀ j ≤ b, pullP mp m (KprocFrom C gs ins v0 (a + j)) =
      KprocFrom Cl ls (fun j => pullP mp m (ins (a + j))) (pullP mp m (KprocFrom C gs ins v0 a)) j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjb : j < b := by omega
    have e1 : KprocFrom C gs ins v0 (a + (j + 1)) =
        (propPat (tickOps C (a + j)) (KprocFrom C gs ins v0 (a + j)) + ins (a + j)) +
          corrAt gs (a + j) (propPat (tickOps C (a + j)) (KprocFrom C gs ins v0 (a + j)) +
            ins (a + j)) := by
      rw [show a + (j + 1) = (a + j) + 1 by omega]; rfl
    rw [e1]
    simp only [KprocFrom]
    rw [← ih (by omega)]
    have hpush : ∀ x : Pat N × Pat N, pullP mp m (propPat (tickOps C (a + j)) x) =
        propPat (tickOps Cl j) (pullP mp m x) := by
      intro x
      rw [← pull_restrict mp (propPat _ x), propPat_restrict _ _ (hB1 j hjb) x, pull_restrict,
        hB2 j hjb, relabel_propPat mp (goodMap_inj mp m hg), pull_restrict]
    set K' := propPat (tickOps C (a + j)) (KprocFrom C gs ins v0 (a + j)) + ins (a + j)
    have hK' : pullP mp m K' = propPat (tickOps Cl j) (pullP mp m (KprocFrom C gs ins v0 (a + j))) +
        pullP mp m (ins (a + j)) := by
      simp only [K', pullP_add, hpush]
    rw [pullP_add, hK']
    congr 1
    unfold corrAt
    rw [pullP_sum, List.map_map, list_sum_split _ (meets mp m)]
    have hzero : (((gs.filter fun s => s.tick == a + j).filter fun s => !meets mp m s).map
        (pullP mp m ∘ fun s => (corrPat s (keyN s K'.1) : Pat N × Pat N))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        beq_iff_eq, Function.comp] at hx
      obtain ⟨s, ⟨⟨hs, _⟩, hm⟩, rfl⟩ := hx
      exact pull_corr_out mp m hg s (hgt s hs) hm _
    rw [hzero, add_zero, hB3 j hjb, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp]
    simp only [List.mem_filter] at hs
    rw [corrPat_place mp m hg a s (hls s hs.1) K'.1, ← hK']
    rfl

lemma KprocFrom_congr {m : ℕ} (C : Circuit m) (ls : List GStep) (ins ins' : ℕ → Pat m × Pat m)
    (v0 : Pat m × Pat m) (t : ℕ) (h : ∀ j < t, ins j = ins' j) :
    KprocFrom C ls ins v0 t = KprocFrom C ls ins' v0 t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [KprocFrom]; rw [ih fun j hj => h j (by omega), h t (by omega)]

end L2

end Q

end FTQC
