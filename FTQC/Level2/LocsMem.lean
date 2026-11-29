/-
# Level 2: the locations and Paulis enumerated by the single-fault check

* `mem_locsAt_op`, `mem_locsAt_idle`: an operation of the template at tick `t`, and a local qubit
  the tick does not touch and the template has not measured before, are locations of `locsAt`.
* `mem_paulisOn`: every nonzero pair of masks supported on a location's qubits is enumerated.
-/
import FTQC.Level2.GadgetSingle
import FTQC.Level2.GadgetSound

namespace FTQC

namespace Q

namespace L2

lemma testBit_foldr_or (l : List ℕ) (i : ℕ) :
    (l.foldr (fun i m => m ||| 2 ^ i) 0).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm, or_comm]

lemma testBit_touchMask (tk : List OpN) (i : ℕ) :
    (touchMask tk).testBit i = true ↔ ∃ op ∈ tk, i ∈ op.idx := by
  unfold touchMask; rw [testBit_foldr_or, List.mem_flatMap]

lemma testBit_measMask (ops : List OpN) (i : ℕ) :
    (measMask ops).testBit i = true ↔ ∃ op ∈ ops, i ∈ measIdx op := by
  unfold measMask; rw [testBit_foldr_or, List.mem_flatMap]

lemma mem_locsAt_op (L : LType) (t : ℕ) (x : OpN) (hx : x ∈ L.tpl.getD t []) :
    x.idx ∈ locsAt L t := by
  unfold locsAt
  exact List.mem_append_left _ (List.mem_map_of_mem hx)

lemma mem_locsAt_idle (L : LType) (t i : ℕ) (hi : i < L.m)
    (hnm : ¬ ∃ op ∈ (L.tpl.take t).flatten, i ∈ measIdx op)
    (hnt : ¬ ∃ op ∈ L.tpl.getD t [], i ∈ op.idx) : [i] ∈ locsAt L t := by
  rw [← testBit_measMask] at hnm
  rw [← testBit_touchMask] at hnt
  simp only [Bool.not_eq_true] at hnm hnt
  unfold locsAt
  refine List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩,
    rfl⟩)
  rw [hnm, hnt]; rfl

lemma rowMask_filter (qs : List ℕ) (x : ℕ) (hx : ∀ b, x.testBit b = true → b ∈ qs) :
    rowMask (qs.filter fun b => x.testBit b) = x := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [rowMask_bit]
  by_cases h : x.testBit b = true
  · simp [h, hx b h]
  · simp only [Bool.not_eq_true] at h
    simp [h]

/-- **Every nonzero Pauli on a location's qubits is enumerated.** -/
lemma mem_paulisOn (qs : List ℕ) (x z : ℕ) (hx : ∀ b, x.testBit b = true → b ∈ qs)
    (hz : ∀ b, z.testBit b = true → b ∈ qs) (hne : (x, z) ≠ (0, 0)) : (x, z) ∈ paulisOn2 qs := by
  unfold paulisOn2 subMasks
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, ?_, List.mem_map.mpr ⟨z, ?_, rfl⟩⟩, ?_⟩
  · exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr List.filter_sublist, rowMask_filter qs x hx⟩
  · exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr List.filter_sublist, rowMask_filter qs z hz⟩
  · simpa using hne

/-- **A single fault with codeword input** (on the locations of `locsAt`). -/
theorem gadget_single2 (L : LType) (hL : L.tpl.length = 16) (hs : silentOK L = true)
    (hcs : inCodesOK L = true) (hz : zeroOK L = true) (t : ℕ) (ht : t ≤ 16)
    (h1 : singleOK2_t L t = true) (c : ℕ × ℕ) (hc : CodeIn L c) (qs : List ℕ)
    (hqs : qs ∈ locsAt L t) (p : ℕ × ℕ) (hp : p ∈ paulisOn2 qs) :
    mainM L (mdelta L c fun j => if j = t then p else (0, 0)) = (0, 0) := by
  rw [show c = pxor c (0, 0) by simp [pxor], mdelta_code L hL hs hcs c hc]
  have hchk := List.all_eq_true.mp h1 qs hqs
  have hchk2 := beq_iff_eq.mp (List.all_eq_true.mp hchk p hp)
  unfold mdelta
  simp only
  rw [show (16 : ℕ) = t + (16 - t) by omega, mK_split, mK_zero_before L hz _ t (fun j hj => by
    rw [if_neg (by omega)])]
  have hpa : (if L.inb = [] then ((0 : ℕ), (0 : ℕ)) else mdec L.blk (0, 0)) = (0, 0) := by
    split_ifs <;> simp [mdec_zero]
  rw [hpa, mprop_zero]
  simp only [Nat.xor_zero]
  exact hchk2

end L2

end Q

end FTQC
