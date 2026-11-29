/-
# Detector certificates

A detector row is a bitmask over qubits; its parity on the final record is deterministic (zero) in
the ideal run if a Z-type pattern at the start propagates to the row, as a pure Z-type pattern,
with sign `+` (`Q.detector`). `detsOK` checks a list of rows against a list of such certificates
by computation on bitmasks; `detsOK_sound` is its soundness.
-/
import Mathlib
import FTQC.Quantum.Noise
import FTQC.Quantum.Check

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## The checks -/

/-- the detector certificates -/
def detsOK (L : List (Op n)) (rows certs : List ℕ) : Bool :=
  rows.length == certs.length && (rows.zip certs).all fun wb =>
    let st := iterN L (0, wb.2, false)
    st.1 == 0 && st.2.1 == wb.1 && !st.2.2

/-! ## Soundness of the checks -/

lemma frame_zero_zero (C : Circuit n) (k : ℕ) : frame C (fun _ => 0) 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frame]; split_ifs <;> simp [ih]

/-- every certified row is a detector of the ideal run -/
lemma detsOK_sound (C : Circuit n) (hC : CXOk C) (rows certs : List ℕ)
    (h : detsOK C.locs rows certs = true) (w : ℕ) (hw : w ∈ rows) (r : Pat n)
    (hr : irun C (init0 : Vec n Unit) C.locs.length r () ≠ 0) : dot (toPat n w) r = 0 := by
  unfold detsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < certs.length := hlen ▸ hi
  have hz : (rows[i], certs[i]) ∈ rows.zip certs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi'], by simp⟩
  have := hall _ hz
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  obtain ⟨f1, f2⟩ := frame_zero_eq C 0 certs[i] C.locs.length le_rfl
  rw [List.take_of_length_le le_rfl] at f1 f2
  rw [toPat_zero] at f1 f2
  apply detector C hC (toPat n certs[i]) (toPat n rows[i])
  · rw [f1]; simp [toPP, h1, h2]
  · rw [f2, h3]; rfl
  · exact hr

/-- the run without insertions is the ideal run -/
lemma prun_zero_eq (C : Circuit n) (ψ : Vec n Unit) (k : ℕ) :
    prun C (fun _ => 0) ψ k = irun C ψ k := rfl

end Q

end FTQC
