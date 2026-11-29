/-
# Level 2: the decoder on a faulty record

`dec2_eq`: for insertions `σ` supported on their locations and a record `r` of the faulty run,
the level-2 decoder `D2` outputs the level-1 decoder `G1` applied to the level-1 detector values
of the decoded blocks of the final corrected frame. The parts:

* the record is the ideal record plus the final frame (`D2_support`, from the detectors);
* the oracle restricted to the rows `R` agrees with the full oracle on every row the decoder
  reads (`G2_congr`);
* the decoded level-1 values are those of `U + V` (`val1_eq`), and `U + V` is the corrected
  frame (`Kproc_eq`, with the key rows final at their step by `stable` and `stepsOK`).
-/
import FTQC.Level2.Chain2

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

lemma seg_beyond (C : Circuit N) (hV : C.Valid) (t : ℕ) (ht : C.ticks.length ≤ t) : seg C t = [] := by
  have htk : tickOps C t = [] := by
    simp [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]
  unfold seg
  rw [htk, List.nil_append]
  simp only [Circuit.idles, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro q _ ⟨_, hm, _⟩
  apply hm
  have hperm := hV.2.2.1
  have hq : q ∈ ((C.ticks.flatten.filter Op.isMeas).flatMap Op.qubits) :=
    hperm.symm.subset (List.mem_finRange q)
  unfold Circuit.measuredBefore
  rwa [List.take_of_length_le ht]

/-- insertions supported on their locations, tick by tick -/
lemma suppSeg_of (C : Circuit N) (hV : C.Valid) (σ : ℕ → Pat N × Pat N) (hσ : SuppLocs C σ) :
    SuppSeg C σ := by
  intro t i hi
  by_cases ht : t < C.ticks.length
  · have hk : segOff C t + i < C.locs.length := by
      have e : C.locs.length = segOff C C.ticks.length := by rw [locs_eq_segs, segsLen]
      rw [e]
      have := segOff_mono C (show t + 1 ≤ C.ticks.length by omega)
      simp only [segOff] at this; omega
    have := hσ (segOff C t + i) hk
    have hg : C.locs.get ⟨segOff C t + i, hk⟩ = (seg C t).get ⟨i, hi⟩ := by
      simp only [List.get_eq_getElem]
      rw [← segs_get C C.ticks.length t ht i hi (by rw [← locs_eq_segs]; exact hk)]
      exact List.getElem_of_eq (locs_eq_segs C) hk
    rw [hg] at this; exact this
  · rw [seg_beyond C hV t (by omega)] at hi; simp at hi

/-- **The level-2 decoder on a faulty record.** -/
theorem dec2_eq (C : Circuit N) (hV : C.Valid) (hC : CXOk C) (gs : List GStep) (n1 : ℕ)
    (hn : 7 * n1 ≤ N) (rows1 : List ℕ) (G1 : ℕ → ℕ) (R : List (List ℕ))
    (hR : ∀ w ∈ R, ∀ r : Pat N, irun C (init0 : Vec N Unit) C.locs.length r () ≠ 0 →
      dot (rowP w) r = 0)
    (hst : stepsOK C gs = true) (hkR : ∀ s ∈ gs, ∀ w ∈ s.keys, w ∈ R)
    (heR : ∀ w1 ∈ rows1, encRow n1 w1 ∈ R)
    (hsR : ∀ w1 ∈ rows1, ∀ q, w1.testBit q = true → ∀ hh ∈ hrows, synRow hh q ∈ R)
    (σ : ℕ → Pat N × Pat N) (hσ : SuppLocs C σ) (r : Pat N)
    (hr : prun C σ init0 C.locs.length r () ≠ 0) :
    D2 C gs n1 rows1 G1 R r =
      G1 (detBits rows1 (rec1 n1 (Kproc C gs (insT C σ) C.ticks.length).1)) := by
  rw [D2_support C hC gs n1 rows1 G1 R hR σ r hr]
  set U := (frame C σ 0 C.locs.length).1 with hUdef
  have hU : U = (Kproc C [] (insT C σ) C.ticks.length).1 := by
    rw [hUdef, frame_eq_Kproc C hV σ hσ]
  set o : List ℕ → ZMod 2 := fun w => dot (rowP w) U with hodef
  unfold D2
  rw [G2_congr C gs n1 rows1 G1 _ o
    (fun s hs w hw => by simp [hkR s hs w hw, hodef])
    (fun w1 hw1 => by simp [heR w1 hw1, hodef])
    (fun w1 hw1 q hq hh hhh => by simp [hsR w1 hw1 q hq hh hhh, hodef])]
  unfold G2
  simp only
  set V := (Vproc C gs o C.ticks.length).1 with hVdef
  -- the corrected frame
  have hσs := suppSeg_of C hV σ hσ
  have ho : ∀ s ∈ gs, ∀ w ∈ s.keys,
      o w = dot (rowP w) (Kproc C [] (insT C σ) (s.tick + 1)).1 := by
    intro s hs w hw
    obtain ⟨h1, h2, _⟩ := stepsOK_sound C gs hst s hs
    simp only [hodef]
    rw [hU]
    apply dot_rowP_congr
    intro q hq
    obtain ⟨_, hm⟩ := h2 w hw q.val hq
    exact (stable C hV [] σ hσs q (s.tick + 1) hm (fun _ h => by simp at h) C.ticks.length h1
      le_rfl).1
  have hK : U + V = (Kproc C gs (insT C σ) C.ticks.length).1 := by
    rw [Kproc_eq C gs (insT C σ) U o ho C.ticks.length, Prod.fst_add, ← hU]
  rw [← hK, detBits_rec1]
  congr 1
  congr 1
  funext w acc
  rw [val1_eq n1 hn U V w]

end L2

end Q

end FTQC
