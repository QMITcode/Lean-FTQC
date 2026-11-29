/-
# Level one: what the decoder outputs mean

The decoder `Bell1.D` is generated data. This file states, by hand, what it computes, so that the
theorem does not rest on the generated integers alone.

* `blockA`, `blockB`, `blockC`: the data qubits of the three logical blocks (0–6, 11–17, 22–28).
* `reads_lt`: every decoder step reads only detector rows `0, …, 48` (syndromes and Goto flags
  and checks); rows 49 and 50 are output-only.
* `D_trivial`: on a record whose 49 read parities all vanish, `D` returns
  `parity(C) + 2 · parity(A ∪ B)`: bit 0 is the Z-basis readout parity of block C, i.e. the
  measured Z_L Z_L of the Bell pair (logical Z of the Steane code is Z on all seven qubits), and
  bit 1 is the X-basis readout parity of blocks A and B, the measured X_L X_L. When syndromes
  are nontrivial, the decoder first applies the Pauli-frame corrections of its tables.

Note that `FaultTolerant C (fun _ => ans) ans (fun _ => 0)` holds for every valid circuit: the
definition says nothing without the decoder. This file and `Bell1NV` (both output bits can be
flipped by two faults) are what make the content of `Bell1.faultTolerant` visible.
-/
import FTQC.Quantum.Bell1

namespace FTQC

namespace Q

namespace Bell1

open Finset

/-- data qubits of block A (|+⟩_L) -/
def blockA : Finset (Fin 77) := (range 7).image fun i => fq i
/-- data qubits of block B (|0⟩_L) -/
def blockB : Finset (Fin 77) := (range 7).image fun i => fq (11 + i)
/-- data qubits of block C (the ZZ check block) -/
def blockC : Finset (Fin 77) := (range 7).image fun i => fq (22 + i)

/-- the parity of a record on a set of qubits -/
def parity (A : Finset (Fin 77)) (r : Pat 77) : ZMod 2 := ∑ i ∈ A, r i

theorem reads_lt : ∀ st ∈ steps, ∀ j ∈ st.reads, j < 49 := by decide +kernel

theorem outs_eq : outs = [49, 50] := by decide +kernel

theorem rows_len : rows.length = 51 := by decide +kernel

theorem row49 : ∀ i : Fin 77, (rows.getD 49 0).testBit i.val = decide (i ∈ blockC) := by
  decide +kernel

theorem row50 : ∀ i : Fin 77, (rows.getD 50 0).testBit i.val = decide (i ∈ blockA ∪ blockB) := by
  decide +kernel

lemma testBit_detBits (rs : List ℕ) (r : Pat 77) (j : ℕ) :
    (detBits rs r).testBit j = if j < rs.length then decide (dot (toPat 77 (rs.getD j 0)) r = 1)
      else false := by
  induction rs generalizing j with
  | nil => simp [detBits]
  | cons w ws ih =>
    simp only [detBits, List.foldr_cons] at ih ⊢
    cases j with
    | zero => simp [Nat.testBit_bit_zero]
    | succ j => rw [Nat.testBit_bit_succ, ih]; simp

lemma dot_mask (w : ℕ) (A : Finset (Fin 77)) (h : ∀ i : Fin 77, w.testBit i.val = decide (i ∈ A))
    (r : Pat 77) : dot (toPat 77 w) r = parity A r := by
  unfold dot parity toPat
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  rw [show ∑ i ∈ univ.filter (· ∉ A), (if w.testBit i.val then (1 : ZMod 2) else 0) * r i = 0 from
    Finset.sum_eq_zero fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi; simp [h i, hi]]
  rw [add_zero, Finset.filter_mem_eq_inter, univ_inter]
  exact Finset.sum_congr rfl fun i hi => by simp [h i, hi]

lemma zmod2_val (x : ZMod 2) : (if x = 1 then 1 else 0 : ℕ) = x.val := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem D_trivial (r : Pat 77) (h : ∀ j < 49, dot (toPat 77 (rows.getD j 0)) r = 0) :
    D r = (parity blockC r).val + 2 * (parity (blockA ∪ blockB) r).val := by
  set a := parity blockC r
  set b := parity (blockA ∪ blockB) r
  have ha : dot (toPat 77 (rows.getD 49 0)) r = a := dot_mask _ _ row49 r
  have hb : dot (toPat 77 (rows.getD 50 0)) r = b := dot_mask _ _ row50 r
  have hy : detBits rows r = (if a = 1 then 2 ^ 49 else 0) + (if b = 1 then 2 ^ 50 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_detBits, rows_len]
    by_cases hj : j < 49
    · rw [if_pos (by omega), h j hj]
      rcases z2_cases a with ha' | ha' <;> rcases z2_cases b with hb' | hb' <;>
        simp only [ha', hb'] <;> simp <;> (revert j; decide)
    · by_cases h49 : j = 49
      · subst h49; rw [if_pos (by norm_num), ha]
        rcases z2_cases a with ha' | ha' <;> rcases z2_cases b with hb' | hb' <;>
          simp [ha', hb'] <;> decide
      · by_cases h50 : j = 50
        · subst h50; rw [if_pos (by norm_num), hb]
          rcases z2_cases a with ha' | ha' <;> rcases z2_cases b with hb' | hb' <;>
            simp [ha', hb'] <;> decide
        · rw [if_neg (by omega)]
          have hlt : (if a = 1 then 2 ^ 49 else 0) + (if b = 1 then 2 ^ 50 else 0) < 2 ^ j := by
            have : 2 ^ 51 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            split_ifs <;> omega
          exact (Nat.testBit_eq_false_of_lt hlt).symm
  unfold D decoderB
  rw [hy, ← zmod2_val a, ← zmod2_val b]
  rcases z2_cases a with ha' | ha' <;> rcases z2_cases b with hb' | hb' <;> simp only [ha', hb'] <;>
    decide +kernel

end Bell1

end Q

end FTQC
