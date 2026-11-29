/-
# Level 2: a fault-free error correction leaves a codeword

For the located location `p'` of macro step `t'` and one of its EC parts `(off, s)`: if no fault
lies in the EC part (the slot over ticks `16 t' .. 16 t' + 12`, data block and slot over ticks
`16 t' + 13 .. 16 t' + 15`), the output block is a codeword at the end of the macro step
(`resid_zero`).
-/
import FTQC.Level2.Glue6
import FTQC.Level2.EcZeroThm

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- the slots of the EC parts are fresh in their templates -/
lemma slot_fresh (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    ∀ i < 22, (ltypeOf o).fresh.testBit (s + i) = true := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_pz.fresh.testBit (11 + i) = true)
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_px.fresh.testBit (11 + i) = true)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (by decide : ∀ i < 22, LT_cx.fresh.testBit (14 + i) = true)
    · exact (by decide : ∀ i < 22, LT_cx.fresh.testBit (36 + i) = true)
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_id.fresh.testBit (7 + i) = true)
  all_goals exact absurd h (by simp)

lemma ecParts_lt (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    s + 22 ≤ (ltypeOf o).m ∧ off + 7 ≤ (ltypeOf o).m := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := h; decide
  · obtain ⟨rfl, rfl⟩ := h; decide
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · obtain ⟨rfl, rfl⟩ := h; decide
  all_goals exact absurd h (by simp)

end L2

end Q

end FTQC
