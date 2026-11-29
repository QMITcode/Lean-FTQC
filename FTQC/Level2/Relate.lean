/-
# Level 2: the decoder's corrections are the corrected frame's

`Kproc_eq`: if every key row of a step at tick `t` already has its final parity in the plain
frame after tick `t` (its qubits are measured by then), then, with the oracle of the final
record, the corrected frame is the plain frame plus the decoder's frame of corrections, at every
tick.
-/
import FTQC.Level2.Proc

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

lemma propPat_add' (ops : List (Op N)) (a b : Pat N × Pat N) :
    propPat ops (a + b) = propPat ops a + propPat ops b := propPat_add ops a b

lemma foldr_key_eq (l : List (List ℕ)) (x y : Pat N) (o : List ℕ → ZMod 2)
    (h : ∀ w ∈ l, dot (rowP w) x = o w + dot (rowP w) y) :
    l.foldr (fun w acc => Nat.bit (decide (dot (rowP w) x = 1)) acc) 0 =
      l.foldr (fun w acc => Nat.bit (decide (o w + dot (rowP w) y = 1)) acc) 0 := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.foldr_cons]
    rw [h w (by simp), ih (fun w' hw' => h w' (by simp [hw']))]

theorem Kproc_eq (C : Circuit N) (gs : List GStep) (ins : ℕ → Pat N × Pat N) (U : Pat N)
    (o : List ℕ → ZMod 2)
    (ho : ∀ s ∈ gs, ∀ w ∈ s.keys,
      o w = dot (rowP w) (Kproc C [] ins (s.tick + 1)).1) :
    ∀ t, Kproc C gs ins t = Kproc C [] ins t + Vproc C gs o t := by
  intro t
  induction t with
  | zero => simp [Kproc, Vproc]
  | succ t ih =>
    have hK : Kproc C gs ins (t + 1) =
        (propPat (tickOps C t) (Kproc C gs ins t) + ins t) +
          corrAt gs t (propPat (tickOps C t) (Kproc C gs ins t) + ins t) := rfl
    have hV : Vproc C gs o (t + 1) = propPat (tickOps C t) (Vproc C gs o t) +
        corrO gs t o (propPat (tickOps C t) (Vproc C gs o t)) := rfl
    rw [hK, hV, Kproc_nil_succ, ih, propPat_add']
    have hc : corrAt gs t (propPat (tickOps C t) (Kproc C [] ins t) + propPat (tickOps C t)
        (Vproc C gs o t) + ins t) = corrO gs t o (propPat (tickOps C t) (Vproc C gs o t)) := by
      unfold corrAt corrO
      congr 1
      refine List.map_congr_left fun s hs => ?_
      simp only [List.mem_filter, beq_iff_eq] at hs
      congr 1
      apply foldr_key_eq
      intro w hw
      rw [ho s hs.1 w hw, hs.2, Kproc_nil_succ]
      simp only [Prod.fst_add, dot_add_right]
      abel
    rw [hc]; abel

end L2

end Q

end FTQC
