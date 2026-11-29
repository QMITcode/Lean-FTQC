/-
# Level 2: measured qubits keep their frame

`stable`: in a valid circuit, once a qubit has been measured no later operation touches it and
no later location sits on it, so the frame tick by tick no longer changes there (for insertions
supported on their locations).

`stepsOK C gs`: a linear pass over the ticks with the mask of measured qubits, checking that
every correction step at tick `t` reads only qubits measured by tick `t`, and targets only qubits
not measured by then. `stepsOK_sound` states both facts.
-/
import FTQC.Level2.Seg
import FTQC.Level2.Relate

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

lemma measuredBefore_mono (C : Circuit N) {a b : ℕ} (h : a ≤ b) (q : Fin N)
    (hq : q ∈ C.measuredBefore a) : q ∈ C.measuredBefore b := by
  unfold Circuit.measuredBefore at hq ⊢
  simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hq ⊢
  obtain ⟨op, ⟨⟨tk, htk, hop⟩, hm⟩, hq⟩ := hq
  exact ⟨op, ⟨⟨tk, (List.take_subset_take_left _ h) htk, hop⟩, hm⟩, hq⟩

lemma tick_avoid (C : Circuit N) (hV : C.Valid) (t : ℕ) (ht : t < C.ticks.length) (q : Fin N)
    (hq : q ∈ C.measuredBefore t) : ∀ op ∈ tickOps C t, q ∉ op.qubits := by
  intro op hop hqo
  have hmem : (C.ticks[t], t) ∈ C.ticks.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [ht]
  have hop' : op ∈ C.ticks[t] := by
    simpa [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using hop
  exact (hV.2.2.2 _ hmem op hop' q hqo).2 hq

lemma propPat_avoid (ops : List (Op N)) (q : Fin N) (h : ∀ op ∈ ops, q ∉ op.qubits)
    (v : Pat N × Pat N) : (propPat ops v).1 q = v.1 q ∧ (propPat ops v).2 q = v.2 q := by
  induction ops generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    rw [propPat_cons]
    obtain ⟨h1, h2⟩ := ih (fun o ho => h o (by simp [ho])) (op.fwd v)
    rw [h1, h2]
    have := fwd_restrict_out op {q} (fun r hr hrq => by
      rw [Finset.mem_singleton] at hrq; subst hrq; exact h op (by simp) hr) v
    simp only [restrictP, Prod.mk.injEq] at this
    exact ⟨by simpa [proj] using congrFun this.1 q, by simpa [proj] using congrFun this.2 q⟩

lemma insT_avoid (C : Circuit N) (σ : ℕ → Pat N × Pat N) (t : ℕ) (q : Fin N)
    (hσ : ∀ i (hi : i < (seg C t).length), SuppIn ((seg C t).get ⟨i, hi⟩).qubits.toFinset
      (σ (segOff C t + i)))
    (hq : ∀ op ∈ seg C t, q ∉ op.qubits) : (insT C σ t).1 q = 0 ∧ (insT C σ t).2 q = 0 := by
  unfold insT
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  constructor <;> refine Finset.sum_eq_zero fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · have := (hσ i hi).1
    simp only [supported, mem_filter, mem_univ, true_and] at this
    exact this q (by simpa using hq _ (List.get_mem _ ⟨i, hi⟩))
  · have := (hσ i hi).2
    simp only [supported, mem_filter, mem_univ, true_and] at this
    exact this q (by simpa using hq _ (List.get_mem _ ⟨i, hi⟩))

lemma list_sum_at (l : List (Pat N × Pat N)) (q : Fin N) (h : ∀ x ∈ l, x.1 q = 0 ∧ x.2 q = 0) :
    l.sum.1 q = 0 ∧ l.sum.2 q = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨i1, i2⟩ := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨h1, h2⟩ := h x (by simp)
    simp only [List.sum_cons, Prod.fst_add, Prod.snd_add, Pi.add_apply, i1, i2, h1, h2, add_zero,
      and_self]

/-- the insertions of a tick are supported on its segment's locations -/
def SuppSeg (C : Circuit N) (σ : ℕ → Pat N × Pat N) : Prop :=
  ∀ t i (hi : i < (seg C t).length), SuppIn ((seg C t).get ⟨i, hi⟩).qubits.toFinset
    (σ (segOff C t + i))

/-- **Measured qubits keep their frame.** -/
theorem stable (C : Circuit N) (hV : C.Valid) (gs : List GStep) (σ : ℕ → Pat N × Pat N)
    (hσ : SuppSeg C σ) (q : Fin N) (t0 : ℕ) (hq : q ∈ C.measuredBefore t0)
    (hgs : ∀ s ∈ gs, t0 ≤ s.tick → ∀ key, (corrPat s key : Pat N × Pat N).1 q = 0 ∧
      (corrPat s key : Pat N × Pat N).2 q = 0) :
    ∀ t, t0 ≤ t → t ≤ C.ticks.length →
      (Kproc C gs (insT C σ) t).1 q = (Kproc C gs (insT C σ) t0).1 q ∧
      (Kproc C gs (insT C σ) t).2 q = (Kproc C gs (insT C σ) t0).2 q := by
  intro t h1 h2
  induction t with
  | zero => have : t0 = 0 := by omega
            subst this; exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
    have hqt : q ∈ C.measuredBefore t := measuredBefore_mono C (by omega) q hq
    have hops := tick_avoid C hV t (by omega) q hqt
    have hseg : ∀ op ∈ seg C t, q ∉ op.qubits := by
      intro op hop
      rcases List.mem_append.mp hop with h' | h'
      · exact hops op h'
      · simp only [Circuit.idles, List.mem_map, List.mem_filter, decide_eq_true_eq] at h'
        obtain ⟨r, ⟨_, _, hr, _⟩, rfl⟩ := h'
        simp only [Op.qubits, List.mem_singleton]
        rintro rfl; exact hr hqt
    obtain ⟨p1, p2⟩ := propPat_avoid _ q hops (Kproc C gs (insT C σ) t)
    obtain ⟨n1, n2⟩ := insT_avoid C σ t q (hσ t) hseg
    have hc : (corrAt gs t (propPat (tickOps C t) (Kproc C gs (insT C σ) t) + insT C σ t)).1 q = 0 ∧
        (corrAt gs t (propPat (tickOps C t) (Kproc C gs (insT C σ) t) + insT C σ t)).2 q = 0 := by
      unfold corrAt
      apply list_sum_at
      intro x hx
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hx
      obtain ⟨s, ⟨hs, hst⟩, rfl⟩ := hx
      exact hgs s hs (by omega) _
    simp only [Kproc, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [p1, p2, n1, n2, hc.1, hc.2, i1, i2]; simp

/-! ## The correction steps of the concatenated circuit, and their check -/

/-- the correction steps of every instance, placed: macro step `k` starts at tick `16 k` -/
def gsteps {n1 : ℕ} (C1 : Circuit n1) : List GStep :=
  ((macroInsts n1 0 (macroList C1)).1.zipIdx).flatMap fun p => p.1.flatMap fun I =>
    I.2.2.1.map fun s =>
      { tick := 16 * p.2 + s.tick
        keys := s.keys.map fun i => (I.2.1.getD i []).map fun x => I.2.2.2.getD x 0
        table := s.table
        target := (List.range 7).map fun i => I.2.2.2.getD (s.target + i) 0
        zsec := s.zsec }

/-- the masks of the measured qubits before each tick: entry `t` is the mask of
`measuredBefore t` -/
def measMasks (N : ℕ) : ℕ → List (List (Op N)) → List ℕ
  | m, [] => [m]
  | m, tk :: rest => m :: measMasks N (m ||| maskOf (measQ tk)) rest

/-- the step check: keys measured by the step's tick, targets not -/
def stepsOK (C : Circuit N) (gs : List GStep) : Bool :=
  let ms := measMasks N 0 C.ticks
  gs.all fun s =>
    let m := ms.getD (s.tick + 1) 0
    decide (s.tick + 1 ≤ C.ticks.length) &&
    (s.keys.all fun w => w.all fun q => decide (q < N) && m.testBit q) &&
    (s.target.all fun q => decide (q < N) && !m.testBit q)

lemma measMasks_get (C : Circuit N) : ∀ t ≤ C.ticks.length,
    (measMasks N 0 C.ticks).getD t 0 = maskOf (C.measuredBefore t) := by
  have key : ∀ (L : List (List (Op N))) (m : ℕ) (pre : List (List (Op N))),
      m = maskOf (((pre.flatten).filter Op.isMeas).flatMap Op.qubits) →
      ∀ t ≤ L.length, (measMasks N m L).getD t 0 =
        maskOf ((((pre ++ L.take t).flatten).filter Op.isMeas).flatMap Op.qubits) := by
    intro L
    induction L with
    | nil => intro m pre hm t ht; simp at ht; subst ht; simp [measMasks, hm]
    | cons tk rest ih =>
      intro m pre hm t ht
      cases t with
      | zero => simp [measMasks, hm]
      | succ t =>
        simp only [measMasks, List.getD_cons_succ, List.take_succ_cons]
        rw [ih (m ||| maskOf (measQ tk)) (pre ++ [tk]) (by
          rw [hm, ← maskOf_append]; simp [measQ, List.flatten_append, List.filter_append,
            List.flatMap_append]) t (by simpa using ht)]
        simp
  intro t ht
  have := key C.ticks 0 [] (by simp [maskOf]) t ht
  simpa [Circuit.measuredBefore] using this

theorem stepsOK_sound (C : Circuit N) (gs : List GStep) (h : stepsOK C gs = true) (s : GStep)
    (hs : s ∈ gs) :
    s.tick + 1 ≤ C.ticks.length ∧
    (∀ w ∈ s.keys, ∀ q ∈ w, ∃ hq : q < N, (⟨q, hq⟩ : Fin N) ∈ C.measuredBefore (s.tick + 1)) ∧
    (∀ q ∈ s.target, ∃ hq : q < N, (⟨q, hq⟩ : Fin N) ∉ C.measuredBefore (s.tick + 1)) := by
  unfold stepsOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h s hs
  rw [measMasks_get C _ h1] at h2 h3
  refine ⟨h1, fun w hw q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨hlt, hb⟩ := h2 w hw q hq
    exact ⟨hlt, mem_of_testBit_maskOf hb⟩
  · obtain ⟨hlt, hb⟩ := h3 q hq
    refine ⟨hlt, fun hm => ?_⟩
    rw [testBit_maskOf_of_mem hm] at hb; exact Bool.noConfusion hb

end L2

end Q

end FTQC
