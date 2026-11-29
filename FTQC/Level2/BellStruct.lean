/-
# Level 2: structural kernel checks of the level-2 Bell-pair check

Each is one linear pass with a mask (a single natural number), which the kernel evaluates
eagerly:

* `C2_dj`: the qubit maps of the locations of each macro step are jointly without repetition
  and in range;
* `C2_prepFirst`, `C2_measLast`: in the operation list of `C2`, every preparation comes before
  all other operations on its qubit, and nothing acts on a qubit after its measurement;
* `bell1_prepFirst`: the same for preparations at level 1.
-/
import FTQC.Level2.DetsComp
import FTQC.Level2.BellDefs

set_option maxRecDepth 200000

namespace FTQC

namespace Q

namespace L2

/-- no repetition, by a mask -/
def ndN : ℕ → List ℕ → Bool
  | _, [] => true
  | m, x :: l => !m.testBit x && ndN (m ||| 2 ^ x) l

lemma ndN_sound : ∀ (l : List ℕ) (m : ℕ), ndN m l = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | x :: l, m, h => by
    simp only [ndN, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨h1, h2⟩ := ndN_sound l _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, h1⟩, fun y hy => ?_⟩
    · have := h2 x hx; simp [Nat.testBit_or, Nat.testBit_two_pow] at this
    · rcases List.mem_cons.mp hy with rfl | hy
      · simpa using h.1
      · have := h2 y hy; simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1

theorem bell1_prepFirst : PrepFirst (opsOf Bell1.circ) :=
  prepFirst_of _ (by rw [opsOf]; decide +kernel)

theorem C2_dj_check : ((MLs Bell1.circ).all fun G =>
    ndN 0 (G.flatMap mapOf) && (G.flatMap mapOf).all (· < 21945)) = true := by decide +kernel

theorem C2_dj : ∀ G ∈ MLs Bell1.circ, DJ (N := concN Bell1.circ) G := by
  intro G hG
  have h := List.all_eq_true.mp C2_dj_check G hG
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨(ndN_sound _ 0 h.1).1, fun p hp x hx => ?_⟩
  rw [concN_bell]
  exact h.2 x (List.mem_flatMap.mpr ⟨p, hp, hx⟩)

theorem C2_prepFirst : PrepFirst (opsOf C2) := prepFirst_of _ (by decide +kernel)

theorem C2_measLast : MeasLast (opsOf C2) := measLast_of _ (by decide +kernel)

end L2

end Q

end FTQC
