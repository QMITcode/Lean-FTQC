/-
# A linear-time validity check

`Circuit.Valid` as stated in the specification recomputes prefixes of the circuit for every tick
and qubit; on the level-2 circuit (21,945 qubits, 304 ticks) that is far beyond the kernel.
`fastValid` makes one pass over the ticks with two bitmasks (prepared, measured qubits).
`fastValid_sound`: it implies `Circuit.Valid`.
-/
import FTQC.Level2.Ticks

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {N : ℕ}

/-- the bitmask of a list of qubits -/
def maskOf (l : List (Fin N)) : ℕ := l.foldr (fun q m => m ||| 2 ^ q.val) 0

lemma testBit_maskOf_iff (l : List (Fin N)) (i : ℕ) :
    (maskOf l).testBit i = true ↔ ∃ q ∈ l, q.val = i := by
  induction l with
  | nil => simp [maskOf]
  | cons q l ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    exact or_comm

lemma maskOf_append (a b : List (Fin N)) : maskOf (a ++ b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, testBit_maskOf_iff, testBit_maskOf_iff, testBit_maskOf_iff]
  simp only [List.mem_append]; constructor
  · rintro ⟨q, hq | hq, h⟩
    exacts [Or.inl ⟨q, hq, h⟩, Or.inr ⟨q, hq, h⟩]
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    exacts [⟨q, Or.inl hq, h⟩, ⟨q, Or.inr hq, h⟩]

/-- every qubit of `l` is new for the mask `m`, and `l` has no repetition -/
def ndm : ℕ → List (Fin N) → Bool
  | _, [] => true
  | m, q :: l => !m.testBit q.val && ndm (m ||| 2 ^ q.val) l

lemma ndm_sound : ∀ (m : ℕ) (l : List (Fin N)), ndm m l = true →
    l.Nodup ∧ ∀ q ∈ l, m.testBit q.val = false := by
  intro m l
  induction l generalizing m with
  | nil => simp
  | cons q l ih =>
    intro h
    simp only [ndm, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hq => ?_, h1⟩, fun r hr => ?_⟩
    · have := h2 q hq
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this; simp at this
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h.1
      · have := h2 r hr
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

/-- the qubits prepared (measured) in a tick -/
def prepQ (tk : List (Op N)) : List (Fin N) := (tk.filter Op.isPrep).flatMap Op.qubits
def measQ (tk : List (Op N)) : List (Fin N) := (tk.filter Op.isMeas).flatMap Op.qubits

/-- the check of one tick, given the prepared and measured masks before it -/
def tickOK (pm mm : ℕ) (tk : List (Op N)) : Bool :=
  ndm 0 (Circuit.touched tk) &&
  tk.all (fun op => op.qubits.all fun q => !mm.testBit q.val && (op.isPrep || pm.testBit q.val)) &&
  ndm pm (prepQ tk) && ndm mm (measQ tk)

/-- the pass over the ticks -/
def checkTicks (N : ℕ) : ℕ → ℕ → List (List (Op N)) → Bool
  | pm, mm, [] => pm == 2 ^ N - 1 && mm == 2 ^ N - 1
  | pm, mm, tk :: rest =>
    tickOK pm mm tk && checkTicks N (pm ||| maskOf (prepQ tk)) (mm ||| maskOf (measQ tk)) rest

/-- the fast validity check -/
def fastValid (C : Circuit N) : Bool := checkTicks N 0 0 C.ticks

lemma preppedBefore_succ (C : Circuit N) (k : ℕ) (hk : k < C.ticks.length) :
    C.preppedBefore (k + 1) = C.preppedBefore k ++ prepQ C.ticks[k] := by
  simp only [Circuit.preppedBefore, prepQ]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
    List.flatten_singleton, List.filter_append, List.flatMap_append]

lemma measuredBefore_succ (C : Circuit N) (k : ℕ) (hk : k < C.ticks.length) :
    C.measuredBefore (k + 1) = C.measuredBefore k ++ measQ C.ticks[k] := by
  simp only [Circuit.measuredBefore, measQ]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
    List.flatten_singleton, List.filter_append, List.flatMap_append]

lemma mem_of_testBit_maskOf {l : List (Fin N)} {q : Fin N} (h : (maskOf l).testBit q.val = true) :
    q ∈ l := by
  obtain ⟨r, hr, he⟩ := (testBit_maskOf_iff l q.val).mp h
  rwa [show q = r from Fin.ext he.symm]

lemma testBit_maskOf_of_mem {l : List (Fin N)} {q : Fin N} (h : q ∈ l) :
    (maskOf l).testBit q.val = true := (testBit_maskOf_iff l q.val).mpr ⟨q, h, rfl⟩

/-- the invariant: after `k` ticks the masks are those of the prepared and measured qubits,
which have no repetition, and every tick so far passed -/
lemma checkTicks_sound (C : Circuit N) :
    ∀ k ≤ C.ticks.length,
      checkTicks N (maskOf (C.preppedBefore k)) (maskOf (C.measuredBefore k)) (C.ticks.drop k)
        = true →
      (C.preppedBefore k).Nodup → (C.measuredBefore k).Nodup →
      (∀ j, k ≤ j → j < C.ticks.length → ∀ op ∈ C.ticks[j]!, ∀ q ∈ op.qubits,
          (op.isPrep = false → q ∈ C.preppedBefore j) ∧ q ∉ C.measuredBefore j) ∧
      (∀ j, k ≤ j → j < C.ticks.length → (Circuit.touched C.ticks[j]!).Nodup) ∧
      (C.preppedBefore C.ticks.length).Nodup ∧ (C.measuredBefore C.ticks.length).Nodup ∧
      maskOf (C.preppedBefore C.ticks.length) = 2 ^ N - 1 ∧
      maskOf (C.measuredBefore C.ticks.length) = 2 ^ N - 1 := by
  intro k hk
  induction h : C.ticks.length - k generalizing k with
  | zero =>
    have hk' : k = C.ticks.length := by omega
    subst hk'
    intro hc hp hm
    rw [List.drop_of_length_le le_rfl] at hc
    simp only [checkTicks, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨fun j h1 h2 => absurd h2 (by omega), fun j h1 h2 => absurd h2 (by omega), hp, hm,
      hc.1, hc.2⟩
  | succ d ih =>
    intro hc hp hm
    have hlt : k < C.ticks.length := by omega
    rw [List.drop_eq_getElem_cons hlt] at hc
    simp only [checkTicks, Bool.and_eq_true] at hc
    obtain ⟨htk, hrest⟩ := hc
    simp only [tickOK, Bool.and_eq_true, List.all_eq_true] at htk
    obtain ⟨⟨⟨hnd, hops⟩, hpr⟩, hms⟩ := htk
    obtain ⟨hpr1, hpr2⟩ := ndm_sound _ _ hpr
    obtain ⟨hms1, hms2⟩ := ndm_sound _ _ hms
    have hp' : (C.preppedBefore (k + 1)).Nodup := by
      rw [preppedBefore_succ C k hlt]
      refine List.nodup_append.mpr ⟨hp, hpr1, fun a ha b hb hab => ?_⟩
      subst hab
      have := hpr2 a hb
      rw [testBit_maskOf_of_mem ha] at this; exact Bool.noConfusion this
    have hm' : (C.measuredBefore (k + 1)).Nodup := by
      rw [measuredBefore_succ C k hlt]
      refine List.nodup_append.mpr ⟨hm, hms1, fun a ha b hb hab => ?_⟩
      subst hab
      have := hms2 a hb
      rw [testBit_maskOf_of_mem ha] at this; exact Bool.noConfusion this
    have hc' : checkTicks N (maskOf (C.preppedBefore (k + 1))) (maskOf (C.measuredBefore (k + 1)))
        (C.ticks.drop (k + 1)) = true := by
      rw [preppedBefore_succ C k hlt, measuredBefore_succ C k hlt, maskOf_append, maskOf_append]
      exact hrest
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (k + 1) (by omega) (by omega) hc' hp' hm'
    refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, r3, r4, r5, r6⟩
    · rcases Nat.eq_or_lt_of_le h1 with hj | h1
      · subst hj
        intro op hop q hq
        rw [getElem!_pos C.ticks k hlt] at hop
        have := hops op hop q hq
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true] at this
        refine ⟨fun hnp => ?_, fun hmem => ?_⟩
        · rcases this.2 with h' | h'
          · rw [hnp] at h'; exact Bool.noConfusion h'
          · exact mem_of_testBit_maskOf h'
        · have := this.1
          rw [testBit_maskOf_of_mem hmem] at this; exact Bool.noConfusion this
      · exact r1 j h1 h2
    · rcases Nat.eq_or_lt_of_le h1 with hj | h1
      · subst hj
        rw [getElem!_pos C.ticks k hlt]; exact (ndm_sound _ _ hnd).1
      · exact r2 j h1 h2

lemma perm_finRange_of_mask (l : List (Fin N)) (hnd : l.Nodup) (hm : maskOf l = 2 ^ N - 1) :
    l.Perm (List.finRange N) := by
  apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange N)).mpr
  intro q
  simp only [List.mem_finRange, iff_true]
  apply mem_of_testBit_maskOf
  rw [hm, Nat.testBit_two_pow_sub_one]
  simp [q.isLt]

/-- **The fast check is sound.** -/
theorem fastValid_sound (C : Circuit N) (h : fastValid C = true) : C.Valid := by
  have h0 := checkTicks_sound C 0 (Nat.zero_le _)
    (by simpa [Circuit.preppedBefore, Circuit.measuredBefore, maskOf] using h)
    (by simp [Circuit.preppedBefore]) (by simp [Circuit.measuredBefore])
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h0
  have hpre : C.preppedBefore C.ticks.length =
      ((C.ticks.flatten.filter Op.isPrep).flatMap Op.qubits) := by
    simp [Circuit.preppedBefore, List.take_of_length_le le_rfl]
  have hmea : C.measuredBefore C.ticks.length =
      ((C.ticks.flatten.filter Op.isMeas).flatMap Op.qubits) := by
    simp [Circuit.measuredBefore, List.take_of_length_le le_rfl]
  refine ⟨fun tk htk => ?_, ?_, ?_, fun p hp op hop q hq => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htk
    have := r2 j (Nat.zero_le _) hj
    rwa [getElem!_pos C.ticks j hj] at this
  · rw [← hpre]; exact perm_finRange_of_mask _ r3 r5
  · rw [← hmea]; exact perm_finRange_of_mask _ r4 r6
  · obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    have hlen : i < C.ticks.length := by simpa using hi
    have hp1 : p.1 = C.ticks[i] := by rw [← hpi]; simp
    have hp2 : p.2 = i := by rw [← hpi]; simp
    have := r1 i (Nat.zero_le _) hlen op (by rw [getElem!_pos C.ticks i hlen, ← hp1]; exact hop) q hq
    rwa [hp2]

end Q

end FTQC
