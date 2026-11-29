/-
# Level 2: codeword and residual parts of a block

Every 7-bit block `x` is a codeword `x ^^^ dec (syn x)` plus a residual `dec (syn x)` of weight at
most one (the code is perfect). `split1`, `split2`: the start mask of a location with one input
block (offset `0`) or two (offsets `0` and `7`), zero elsewhere, is a codeword part in `CodeIn`
plus the residuals of its blocks.
-/
import FTQC.Level2.Glue3

namespace FTQC

namespace Q

namespace L2

/-- the codeword part of a 7-bit block -/
def cwOf (x : ℕ) : ℕ := x ^^^ dec (syn x)

/-- the residual of a 7-bit block -/
def resOf (x : ℕ) : ℕ := dec (syn x)

lemma syn_lt' (x : ℕ) (hx : x < 128) : syn x < 8 := syn_lt x (List.mem_range.mpr hx)

lemma cwOf_code (x : ℕ) (hx : x < 128) : cwOf x ∈ codes := by
  have hp := perfect x (List.mem_range.mpr hx) 0 (by simp)
  rw [Nat.xor_zero, show dec 0 = 0 from rfl, Nat.xor_zero] at hp
  have hd := dec_lt (syn x) (List.mem_range.mpr (syn_lt' x hx))
  simp only [codes, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨?_, hp⟩
  unfold cwOf
  exact Nat.xor_lt_two_pow (n := 7) hx hd

lemma cw_res (x : ℕ) : cwOf x ^^^ resOf x = x := by
  simp [cwOf, resOf, Nat.xor_assoc]

lemma resOf_zero (x : ℕ) (h : syn x = 0) : resOf x = 0 := by
  simp [resOf, h]; rfl

lemma resOf_form (x : ℕ) (hx : x < 128) :
    ∃ a < 8, resOf x = if a = 0 then 0 else 2 ^ (a - 1) := by
  have hs := syn_lt' x hx
  unfold resOf
  interval_cases (syn x)
  · exact ⟨0, by norm_num, rfl⟩
  · exact ⟨1, by norm_num, rfl⟩
  · exact ⟨5, by norm_num, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩
  · exact ⟨7, by norm_num, rfl⟩
  · exact ⟨4, by norm_num, rfl⟩
  · exact ⟨6, by norm_num, rfl⟩
  · exact ⟨3, by norm_num, rfl⟩

lemma xor_mul128 (a b : ℕ) : (a ^^^ b) * 128 = a * 128 ^^^ b * 128 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : ℕ) = 2 ^ 7 from rfl]
  simp only [Nat.testBit_mul_two_pow, Nat.testBit_xor]
  by_cases h : 7 ≤ i <;> simp [h]

lemma split14 (x : ℕ) (hx : x < 2 ^ 14) : x = (x % 128) ^^^ (x / 128 % 128) * 128 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : ℕ) = 2 ^ 7 from rfl]
  simp only [Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i < 7
  · simp [h, show ¬ 7 ≤ i by omega]
  · by_cases h2 : i < 14
    · simp [h, show 7 ≤ i by omega, show i - 7 < 7 by omega, show i - 7 + 7 = i by omega]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [h, show ¬ i - 7 < 7 by omega]

variable {n1 : ℕ}

lemma inCodes_mem (o : Op n1) (off : ℕ) (hoff : off ∈ (ltypeOf o).inb) (c : ℕ) (hc : c ∈ codes) :
    (c * 2 ^ off, 0) ∈ inCodes (ltypeOf o) ∧ (0, c * 2 ^ off) ∈ inCodes (ltypeOf o) := by
  unfold inCodes
  constructor <;> refine List.mem_flatMap.mpr ⟨off, hoff, List.mem_flatMap.mpr ⟨c, hc, by simp⟩⟩

/-- **One input block.** -/
lemma split1 (o : Op n1) (h0 : (0 : ℕ) ∈ (ltypeOf o).inb) (u : ℕ × ℕ) (h1 : u.1 < 128)
    (h2 : u.2 < 128) :
    CodeIn (ltypeOf o) (cwOf u.1, cwOf u.2) ∧ u = pxor (cwOf u.1, cwOf u.2) (resOf u.1, resOf u.2) := by
  refine ⟨⟨[(cwOf u.1, 0), (0, cwOf u.2)], fun w hw => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa using (inCodes_mem o 0 h0 _ (cwOf_code _ h1)).1
    · simpa using (inCodes_mem o 0 h0 _ (cwOf_code _ h2)).2
  · simp [pxor]
  · simp only [pxor, cw_res]

/-- **Two input blocks.** -/
lemma split2 (o : Op n1) (h0 : (0 : ℕ) ∈ (ltypeOf o).inb) (h7 : (7 : ℕ) ∈ (ltypeOf o).inb)
    (u : ℕ × ℕ) (h1 : u.1 < 2 ^ 14) (h2 : u.2 < 2 ^ 14) :
    CodeIn (ltypeOf o) (cwOf (u.1 % 128) ^^^ cwOf (u.1 / 128 % 128) * 128,
      cwOf (u.2 % 128) ^^^ cwOf (u.2 / 128 % 128) * 128) ∧
    u = pxor (cwOf (u.1 % 128) ^^^ cwOf (u.1 / 128 % 128) * 128,
      cwOf (u.2 % 128) ^^^ cwOf (u.2 / 128 % 128) * 128)
      (resOf (u.1 % 128) ^^^ resOf (u.1 / 128 % 128) * 128,
       resOf (u.2 % 128) ^^^ resOf (u.2 / 128 % 128) * 128) := by
  have hm : ∀ y, y % 128 < 128 := fun y => Nat.mod_lt _ (by norm_num)
  refine ⟨⟨[(cwOf (u.1 % 128), 0), (0, cwOf (u.2 % 128)), (cwOf (u.1 / 128 % 128) * 128, 0),
      (0, cwOf (u.2 / 128 % 128) * 128)], fun w hw => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa using (inCodes_mem o 0 h0 _ (cwOf_code _ (hm _))).1
    · simpa using (inCodes_mem o 0 h0 _ (cwOf_code _ (hm _))).2
    · simpa using (inCodes_mem o 7 h7 _ (cwOf_code _ (hm _))).1
    · simpa using (inCodes_mem o 7 h7 _ (cwOf_code _ (hm _))).2
  · simp [pxor]
  · simp only [pxor]
    refine Prod.ext ?_ ?_
    · simp only
      conv_lhs => rw [split14 u.1 h1]
      rw [Nat.xor_assoc, ← Nat.xor_assoc (cwOf (u.1 / 128 % 128) * 128), Nat.xor_comm
        (cwOf (u.1 / 128 % 128) * 128) (resOf (u.1 % 128)), Nat.xor_assoc, ← xor_mul128, cw_res,
        ← Nat.xor_assoc, cw_res]
    · simp only
      conv_lhs => rw [split14 u.2 h2]
      rw [Nat.xor_assoc, ← Nat.xor_assoc (cwOf (u.2 / 128 % 128) * 128), Nat.xor_comm
        (cwOf (u.2 / 128 % 128) * 128) (resOf (u.2 % 128)), Nat.xor_assoc, ← xor_mul128, cw_res,
        ← Nat.xor_assoc, cw_res]

end L2

end Q

end FTQC
