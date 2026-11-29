/-
# Level 2: decoded cuts and the level-1 frame

For a level-2 circuit `C` whose ticks come in macro steps of 16 for the ticks of a level-1
circuit `C1`, and a corrected frame `K`:

* `cutK n1 K t`: the decoded blocks of `K` at the start of macro step `t` (X and Z parts).
* `unprep_zero`: a qubit not prepared by tick `t0`, which no correction step before `t0` targets,
  has a zero frame up to `t0`.
* `cut_stay`: the decoded block of a level-1 qubit with no location in tick `t` does not change
  across macro step `t` (it is measured and stays, or it is not yet prepared and stays zero).
* `cut_frame`: the final decoded blocks are the level-1 frame with the insertions
  `deltaOf C1 (cutK …)` (`telescope`, `frame_eq_Kproc`).
-/
import FTQC.Level2.Chain3
import FTQC.Level2.Lambda
import FTQC.Level2.Level1Loc

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

lemma preppedBefore_mono {n : ℕ} (C : Circuit n) {a b : ℕ} (h : a ≤ b) (q : Fin n)
    (hq : q ∈ C.preppedBefore a) : q ∈ C.preppedBefore b := by
  unfold Circuit.preppedBefore at hq ⊢
  simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hq ⊢
  obtain ⟨op, ⟨⟨tk, htk, hop⟩, hm⟩, hq⟩ := hq
  exact ⟨op, ⟨⟨tk, (List.take_subset_take_left _ h) htk, hop⟩, hm⟩, hq⟩

lemma blockPat_out (target : List ℕ) (ht : 7 ≤ target.length) (m : ℕ) (Q : Fin N)
    (hQ : Q.val ∉ target) : (blockPat target m : Pat N) Q = 0 := by
  unfold blockPat
  rw [if_neg]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
  intro i hi _ he
  apply hQ
  rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

lemma corrPat_out (s : GStep) (ht : 7 ≤ s.target.length) (key : ℕ) (Q : Fin N)
    (hQ : Q.val ∉ s.target) :
    (corrPat s key : Pat N × Pat N).1 Q = 0 ∧ (corrPat s key : Pat N × Pat N).2 Q = 0 := by
  unfold corrPat
  split_ifs <;> simp [blockPat_out _ ht _ Q hQ]

lemma tick_prep_avoid (C : Circuit N) (hV : C.Valid) (t t0 : ℕ) (ht : t + 1 ≤ t0) (Q : Fin N)
    (hQ : Q ∉ C.preppedBefore t0) : ∀ op ∈ tickOps C t, Q ∉ op.qubits := by
  intro op hop hqo
  by_cases htl : t < C.ticks.length
  · have hop' : op ∈ C.ticks[t] := by
      simpa [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl] using hop
    have hmem : (C.ticks[t], t) ∈ C.ticks.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [htl]
    cases hp : op.isPrep
    · exact hQ (preppedBefore_mono C (by omega) Q ((hV.2.2.2 _ hmem op hop' Q hqo).1 hp))
    · apply hQ
      apply preppedBefore_mono C ht Q
      unfold Circuit.preppedBefore
      simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten]
      refine ⟨op, ⟨⟨C.ticks[t], ?_, hop'⟩, hp⟩, hqo⟩
      exact List.mem_iff_getElem.mpr ⟨t, by simp; omega, by simp⟩
  · simp [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : C.ticks.length ≤ t)]
      at hop

/-- **Unprepared qubits.** -/
theorem unprep_zero (C : Circuit N) (hV : C.Valid) (gs : List GStep) (σ : ℕ → Pat N × Pat N)
    (hσ : SuppSeg C σ) (hgt : ∀ s ∈ gs, s.target.length = 7) (Q : Fin N) (t0 : ℕ)
    (hQ : Q ∉ C.preppedBefore t0) (hgs : ∀ s ∈ gs, s.tick + 1 ≤ t0 → Q.val ∉ s.target) :
    ∀ t ≤ t0, (Kproc C gs (insT C σ) t).1 Q = 0 ∧ (Kproc C gs (insT C σ) t).2 Q = 0 := by
  intro t ht
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hops := tick_prep_avoid C hV t t0 ht Q hQ
    have hseg : ∀ op ∈ seg C t, Q ∉ op.qubits := by
      intro op hop
      rcases List.mem_append.mp hop with h' | h'
      · exact hops op h'
      · simp only [Circuit.idles, List.mem_map, List.mem_filter, decide_eq_true_eq] at h'
        obtain ⟨r, ⟨_, hr, _, _⟩, rfl⟩ := h'
        simp only [Op.qubits, List.mem_singleton]
        rintro rfl; exact hQ (preppedBefore_mono C (by omega) _ hr)
    obtain ⟨p1, p2⟩ := propPat_avoid _ Q hops (Kproc C gs (insT C σ) t)
    obtain ⟨n1', n2'⟩ := insT_avoid C σ t Q (hσ t) hseg
    have hc : (corrAt gs t (propPat (tickOps C t) (Kproc C gs (insT C σ) t) + insT C σ t)).1 Q = 0 ∧
        (corrAt gs t (propPat (tickOps C t) (Kproc C gs (insT C σ) t) + insT C σ t)).2 Q = 0 := by
      unfold corrAt
      apply list_sum_at
      intro x hx
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hx
      obtain ⟨s, ⟨hs, hst⟩, rfl⟩ := hx
      exact corrPat_out s (by rw [hgt s hs]) _ Q (hgs s hs (by omega))
    simp only [Kproc, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [p1, p2, n1', n2', hc.1, hc.2, i1, i2]; simp

/-! ## Decoded cuts -/

/-- the decoded blocks of the frame `K` at the start of macro step `t` -/
def cutK (n1 : ℕ) (K : ℕ → Pat N × Pat N) (t : ℕ) : Pat n1 × Pat n1 :=
  (rec1 n1 (K (16 * t)).1, rec1 n1 (K (16 * t)).2)

lemma recBit_congr (x y : Pat N) (q : ℕ)
    (h : ∀ i < 7, x (Fin.ofNat N (7 * q + i)) = y (Fin.ofNat N (7 * q + i))) :
    recBit x q = recBit y q := by
  unfold recBit blockbits
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [h i (List.mem_range.mp hi)]

lemma recBit_zero (q : ℕ) : recBit (0 : Pat N) q = 0 := by
  have : blockbits (0 : Pat N) q = 0 := by
    unfold blockbits
    simp only [Pi.zero_apply, zero_ne_one, decide_false]
    induction (List.range 7) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl
  rw [recBit, this]; rfl

lemma cut_zero (n1 : ℕ) (C : Circuit N) (gs : List GStep) (ins : ℕ → Pat N × Pat N) :
    cutK n1 (Kproc C gs ins) 0 = 0 := by
  simp only [cutK, Nat.mul_zero]
  refine Prod.ext ?_ ?_ <;> funext q <;> exact recBit_zero q.val

variable {n1 : ℕ} [NeZero n1]

/-- **The decoded cut stays on level-1 qubits with no location.** -/
theorem cut_stay (C : Circuit N) (hV : C.Valid) (C1 : Circuit n1) (gs : List GStep)
    (σ : ℕ → Pat N × Pat N) (hσ : SuppSeg C σ) (hgt : ∀ s ∈ gs, s.target.length = 7)
    (hst : stepsOK C gs = true) (hT : C.ticks.length = 16 * C1.ticks.length)
    (HM : ∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∈ C1.measuredBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∈ C.measuredBefore (16 * t))
    (HP : ∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∉ C1.preppedBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∉ C.preppedBefore (16 * t))
    (HT : ∀ s ∈ gs, ∀ Q ∈ s.target, ∀ hQ : Q < N, (⟨Q, hQ⟩ : Fin N) ∈ C.preppedBefore (s.tick + 1))
    (t : ℕ) (ht : t < C1.ticks.length) (q : Fin n1) (hq : ∀ o ∈ seg C1 t, q ∉ o.qubits) :
    (cutK n1 (Kproc C gs (insT C σ)) (t + 1)).1 q = (cutK n1 (Kproc C gs (insT C σ)) t).1 q ∧
      (cutK n1 (Kproc C gs (insT C σ)) (t + 1)).2 q = (cutK n1 (Kproc C gs (insT C σ)) t).2 q := by
  set K := Kproc C gs (insT C σ)
  suffices hb : ∀ i < 7, (K (16 * (t + 1))).1 (Fin.ofNat N (7 * q.val + i)) =
      (K (16 * t)).1 (Fin.ofNat N (7 * q.val + i)) ∧
      (K (16 * (t + 1))).2 (Fin.ofNat N (7 * q.val + i)) = (K (16 * t)).2 (Fin.ofNat N (7 * q.val + i)) by
    exact ⟨recBit_congr _ _ _ fun i hi => (hb i hi).1, recBit_congr _ _ _ fun i hi => (hb i hi).2⟩
  intro i hi
  set Q : Fin N := Fin.ofNat N (7 * q.val + i)
  by_cases hm : q ∈ C1.measuredBefore t
  · -- measured: the block stays
    have hQ := HM t ht.le q hm i hi
    have hgs : ∀ s ∈ gs, 16 * t ≤ s.tick → ∀ key, (corrPat s key : Pat N × Pat N).1 Q = 0 ∧
        (corrPat s key : Pat N × Pat N).2 Q = 0 := by
      intro s hs hts key
      refine corrPat_out s (by rw [hgt s hs]) key Q fun hmem => ?_
      obtain ⟨_, _, h3⟩ := stepsOK_sound C gs hst s hs
      obtain ⟨hlt, hnm⟩ := h3 Q.val hmem
      exact hnm (measuredBefore_mono C (by omega) _ hQ)
    obtain ⟨e1, e2⟩ := stable C hV gs σ hσ Q (16 * t) hQ hgs (16 * (t + 1)) (by omega) (by omega)
    exact ⟨e1, e2⟩
  · -- not measured, so not yet prepared: the block is zero
    have hnp : q ∉ C1.preppedBefore (t + 1) := by
      intro hp
      rw [preppedBefore_succ C1 t ht, List.mem_append] at hp
      rcases hp with hp | hp
      · apply hq (.idle q) _ (by simp [Op.qubits])
        unfold seg
        refine List.mem_append_right _ ?_
        simp only [Circuit.idles, List.mem_map, List.mem_filter, decide_eq_true_eq]
        refine ⟨q, ⟨List.mem_finRange q, hp, hm, ?_⟩, rfl⟩
        intro htq
        obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp htq
        exact hq o (List.mem_append_left _ ho) hqo
      · obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp hp
        exact hq o (by unfold seg; rw [tickOps_get C1 t ht]; exact
          List.mem_append_left _ (List.mem_filter.mp ho).1) hqo
    have hQ := HP (t + 1) ht q hnp i hi
    have hgs : ∀ s ∈ gs, s.tick + 1 ≤ 16 * (t + 1) → Q.val ∉ s.target := by
      intro s hs hts hmem
      exact hQ (preppedBefore_mono C hts _ (HT s hs Q.val hmem Q.isLt))
    have z1 := unprep_zero C hV gs σ hσ hgt Q (16 * (t + 1)) hQ hgs (16 * (t + 1)) le_rfl
    have z0 := unprep_zero C hV gs σ hσ hgt Q (16 * (t + 1)) hQ hgs (16 * t) (by omega)
    exact ⟨z1.1.trans z0.1.symm, z1.2.trans z0.2.symm⟩

lemma deltaOf_supp (C1 : Circuit n1) (cut : ℕ → Pat n1 × Pat n1) : SuppLocs C1 (deltaOf C1 cut) := by
  intro k hk
  have hz : ∀ q : Fin n1, q ∉ (C1.locs.get ⟨k, hk⟩).qubits.toFinset →
      (deltaOf C1 cut k).1 q = 0 ∧ (deltaOf C1 cut k).2 q = 0 := by
    intro q hq
    unfold deltaOf
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    constructor <;> refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun i hi => ?_ <;>
      split_ifs with he
    all_goals first | rfl | skip
    all_goals
      have htl := Finset.mem_range.mp ht
      have hil := Finset.mem_range.mp hi
      have hg : C1.locs.get ⟨k, hk⟩ = (seg C1 t)[i] := by
        simp only [List.get_eq_getElem]
        subst he
        rw [← segs_get C1 C1.ticks.length t htl i hil (by rw [← locs_eq_segs]; exact hk)]
        exact List.getElem_of_eq (locs_eq_segs C1) hk
      have hqs : q ∉ qset C1 t i := by
        simp only [qset, List.getElem?_eq_getElem hil, Option.map_some, Option.getD_some]
        rw [← hg]; exact hq
      simp [restrictP, proj, hqs]
  constructor <;> simp only [supported, mem_filter, mem_univ, true_and] <;> intro q hq
  · exact (hz q hq).1
  · exact (hz q hq).2

/-- **The final decoded blocks are a level-1 frame.** -/
theorem cut_frame (C : Circuit N) (hV : C.Valid) (C1 : Circuit n1) (hV1 : C1.Valid)
    (gs : List GStep) (σ : ℕ → Pat N × Pat N) (hσ : SuppSeg C σ)
    (hgt : ∀ s ∈ gs, s.target.length = 7) (hst : stepsOK C gs = true)
    (hT : C.ticks.length = 16 * C1.ticks.length)
    (HM : ∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∈ C1.measuredBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∈ C.measuredBefore (16 * t))
    (HP : ∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∉ C1.preppedBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∉ C.preppedBefore (16 * t))
    (HT : ∀ s ∈ gs, ∀ Q ∈ s.target, ∀ hQ : Q < N, (⟨Q, hQ⟩ : Fin N) ∈ C.preppedBefore (s.tick + 1)) :
    rec1 n1 (Kproc C gs (insT C σ) C.ticks.length).1 =
      (frame C1 (deltaOf C1 (cutK n1 (Kproc C gs (insT C σ)))) 0 C1.locs.length).1 := by
  rw [frame_eq_Kproc C1 hV1 _ (deltaOf_supp C1 _),
    telescope C1 hV1 _ (cut_zero n1 C gs _) (fun t ht q hq =>
      cut_stay C hV C1 gs σ hσ hgt hst hT HM HP HT t ht q hq) _ le_rfl, cutK, hT]

end L2

end Q

end FTQC
