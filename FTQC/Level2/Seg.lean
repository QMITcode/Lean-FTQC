/-
# Level 2: the frame tick by tick

The locations of a circuit are its ticks' segments (the tick's operations, then its idles), one
after another. `insT C σ t` collects the insertions of the locations of tick `t`.

`frame_eq_Kproc`: for a valid circuit and insertions supported on their locations' qubits, the
frame is the plain corrected frame (`Kproc` with no steps) with the insertions collected by tick.
-/
import FTQC.Level2.Proc

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

/-- the segment of tick `t`: its operations, then its idles -/
def seg (C : Circuit N) (t : ℕ) : List (Op N) := tickOps C t ++ C.idles t (tickOps C t)

/-- where the segment of tick `t` starts in the location list -/
def segOff (C : Circuit N) : ℕ → ℕ
  | 0 => 0
  | t + 1 => segOff C t + (seg C t).length

/-- the insertions of tick `t` -/
def insT (C : Circuit N) (σ : ℕ → Pat N × Pat N) (t : ℕ) : Pat N × Pat N :=
  ∑ i ∈ Finset.range (seg C t).length, σ (segOff C t + i)

lemma locs_eq_segs (C : Circuit N) :
    C.locs = ((List.range C.ticks.length).map (seg C)).flatten := by
  simp only [Circuit.locs]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, seg, tickOps]
    simp only [List.length_map, List.length_zipIdx] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    simp

lemma propPat_idles (C : Circuit N) (t : ℕ) (tk : List (Op N)) (v : Pat N × Pat N) :
    propPat (C.idles t tk) v = v := by
  unfold Circuit.idles
  generalize (List.finRange N).filter _ = l
  induction l generalizing v with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons, propPat_cons]; exact ih _

lemma seg_nodup (C : Circuit N) (hV : C.Valid) (t : ℕ) (ht : t < C.ticks.length) :
    ((seg C t).flatMap Op.qubits).Nodup := by
  have hnd : (Circuit.touched (tickOps C t)).Nodup := by
    have := hV.1 C.ticks[t] (List.getElem_mem ht)
    simpa [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this
  unfold seg
  rw [List.flatMap_append]
  refine List.nodup_append.mpr ⟨hnd, ?_, ?_⟩
  · unfold Circuit.idles
    simp only [List.flatMap_map, Op.qubits, List.flatMap_singleton']
    exact (List.nodup_finRange N).filter _
  · intro a ha b hb hab
    subst hab
    simp only [Circuit.idles, List.flatMap_map, Op.qubits, List.flatMap_singleton',
      List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2.2.2 ha

/-- insertions supported on their locations' qubits -/
def SuppLocs (C : Circuit N) (σ : ℕ → Pat N × Pat N) : Prop :=
  ∀ k (h : k < C.locs.length), SuppIn (C.locs.get ⟨k, h⟩).qubits.toFinset (σ k)

lemma segsLen (C : Circuit N) (T : ℕ) :
    (((List.range T).map (seg C)).flatten).length = segOff C T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [segOff]

lemma segOff_mono (C : Circuit N) {T T' : ℕ} (h : T ≤ T') : segOff C T ≤ segOff C T' := by
  induction T' with
  | zero => have : T = 0 := by omega
            subst this; exact le_rfl
  | succ T' ih =>
    rcases Nat.lt_or_ge T (T' + 1) with h2 | h2
    · have := ih (by omega); simp only [segOff]; omega
    · have : T = T' + 1 := by omega
      subst this; exact le_rfl

lemma segs_get (C : Circuit N) (T' : ℕ) (T : ℕ) (hT : T < T') (i : ℕ) (hi : i < (seg C T).length)
    (h : segOff C T + i < (((List.range T').map (seg C)).flatten).length) :
    (((List.range T').map (seg C)).flatten)[segOff C T + i] = (seg C T)[i] := by
  induction T' with
  | zero => omega
  | succ T' ih =>
    simp only [List.range_succ, List.map_append, List.flatten_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at h ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hT with hlt | heq
    · have hl : segOff C T + i < (((List.range T').map (seg C)).flatten).length := by
        rw [segsLen]
        have := segOff_mono C (show T + 1 ≤ T' by omega)
        simp only [segOff] at this; omega
      rw [List.getElem_append_left hl]; exact ih hlt hl
    · subst heq
      rw [List.getElem_append_right (by rw [segsLen]; omega)]
      simp only [segsLen, Nat.add_sub_cancel_left]

lemma frameL_segs (C : Circuit N) (hV : C.Valid) (σ : ℕ → Pat N × Pat N) (hσ : SuppLocs C σ) :
    ∀ T ≤ C.ticks.length,
      frameL (((List.range T).map (seg C)).flatten) σ 0 = Kproc C [] (insT C σ) T := by
  intro T hT
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, frameL_append, ih (by omega),
      Kproc_nil_succ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hlen : (((List.range T).map (seg C)).flatten).length = segOff C T := by
      clear ih hT
      induction T with
      | zero => rfl
      | succ T ih2 =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih2]
        simp [segOff]
    rw [hlen]
    rw [frameL_disjoint (seg C T) (seg_nodup C hV T (by omega))]
    · unfold seg
      rw [propPat, List.foldl_append]
      have := propPat_idles C T (tickOps C T)
        ((tickOps C T).foldl (fun v op => op.fwd v) (Kproc C [] (insT C σ) T))
      unfold propPat at this
      rw [this]; rfl
    · intro i hi
      have hk : segOff C T + i < C.locs.length := by
        have e : C.locs.length = segOff C C.ticks.length := by rw [locs_eq_segs, segsLen]
        rw [e]
        have := segOff_mono C (show T + 1 ≤ C.ticks.length by omega)
        simp only [segOff] at this; omega
      have := hσ (segOff C T + i) hk
      have hg : C.locs.get ⟨segOff C T + i, hk⟩ = (seg C T).get ⟨i, hi⟩ := by
        simp only [List.get_eq_getElem]
        rw [← segs_get C C.ticks.length T (by omega) i hi (by rw [← locs_eq_segs]; exact hk)]
        exact List.getElem_of_eq (locs_eq_segs C) hk
      rw [hg] at this; exact this

/-- **The frame, tick by tick.** -/
theorem frame_eq_Kproc (C : Circuit N) (hV : C.Valid) (σ : ℕ → Pat N × Pat N)
    (hσ : SuppLocs C σ) :
    frame C σ 0 C.locs.length = Kproc C [] (insT C σ) C.ticks.length := by
  rw [frame_eq_frameL, ← frameL_segs C hV σ hσ _ le_rfl, ← locs_eq_segs]

end L2

end Q

end FTQC
