/-
# Level 2: the detectors of the level-2 Bell-pair check

`C2_detector`: every one of the 14,016 level-2 rows `R2` is a detector of the ideal run of
`C2 = conc Bell1.circ`. The proof is `conc_detector` (compositional: six location-template
certificates checked by the kernel, and an induction over the 19 macro steps), with the
structural checks of `BellStruct` and the level-1 detector certificates `Bell1.dets`.
-/
import FTQC.Level2.BellStruct

namespace FTQC

namespace Q

namespace L2

/-- the level-1 detector certificates, as frames of Z-type starts -/
lemma detsOK_prop {n : ℕ} (C : Circuit n) (rows certs : List ℕ)
    (h : detsOK C.locs rows certs = true) :
    ∀ w ∈ rows, ∃ z : Pat n, propPat (opsOf C) (0, z) = (0, toPat n w) := by
  intro w hw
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
  obtain ⟨⟨h1, h2⟩, _⟩ := this
  obtain ⟨f1, _⟩ := frame_zero_eq C 0 certs[i] C.locs.length le_rfl
  rw [List.take_of_length_le le_rfl, toPat_zero] at f1
  refine ⟨toPat n certs[i], ?_⟩
  rw [propPat_filter, ← locs_filter, ← propPat_filter, ← frameL_zero_ins, ← frame_eq_frameL, f1]
  simp [toPP, h1, h2]

/-- **Every level-2 row is a detector of the ideal run.** -/
theorem C2_detector (j : ℕ) (hj : j < R2.length) {E : Type*} [Fintype E] (e0 : E → ℂ)
    (r : Pat (concN Bell1.circ)) (e : E) (hne : irun C2 (init e0) C2.locs.length r e ≠ 0) :
    dot (rowP R2[j]) r = 0 :=
  conc_detector Bell1.circ Bell1.valid bell1_prepFirst C2_dj C2_prepFirst C2_measLast C2_cx
    Bell1.rows (detsOK_prop _ _ _ Bell1.dets) R2[j] (List.getElem_mem hj) e0 r e hne

end L2

end Q

end FTQC
