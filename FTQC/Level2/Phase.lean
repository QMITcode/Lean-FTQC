/-
# Level 2: the sign of a Z-to-Z frame vanishes

* `PrepFirst L`: in the list of operations `L`, every preparation comes before every other
  operation on its qubits. `MeasLast L`: nothing acts on a qubit after its measurement. Both are
  checked by one pass with a mask (`firstB`, `firstB_sound`).
* `phaseL_zero`: in such a list, a frame that starts with no X part on the prepared qubits and
  ends with no X part on the measured qubits picks up no sign: the only signed operations are the
  Hadamards of `prepX` (on a fresh qubit, where the X part is still that of the start) and of
  `measX` (on a qubit that nothing touches afterwards, where the Z part before is the X part at
  the end).
* `detector_of_prop`: for a circuit whose operation list has both properties, a Z-type start
  propagating to the Z-type pattern `w` makes `w` a detector of the ideal run.
-/
import FTQC.Level2.Place

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n : ℕ}

/-- every operation satisfying `p` comes before every other operation on its qubits -/
def FirstP (p : Op n → Bool) (L : List (Op n)) : Prop :=
  ∀ A op B, L = A ++ op :: B → p op = true → ∀ q ∈ op.qubits, ∀ op' ∈ A, q ∉ op'.qubits

/-- preparations first -/
def PrepFirst (L : List (Op n)) : Prop := FirstP Op.isPrep L

/-- measurements last -/
def MeasLast (L : List (Op n)) : Prop :=
  ∀ A op B, L = A ++ op :: B → op.isMeas = true → ∀ q ∈ op.qubits, ∀ op' ∈ B, q ∉ op'.qubits

/-- the check, with the mask of the qubits touched so far -/
def firstB (p : Op n → Bool) : ℕ → List (Op n) → Bool
  | _, [] => true
  | m, op :: ops => (!p op || op.qubits.all fun q => !m.testBit q.val) &&
      firstB p (m ||| maskOf op.qubits) ops

lemma firstB_sound (p : Op n → Bool) : ∀ (L : List (Op n)) (m : ℕ), firstB p m L = true →
    ∀ A op B, L = A ++ op :: B → p op = true → ∀ q ∈ op.qubits,
      m.testBit q.val = false ∧ ∀ op' ∈ A, q ∉ op'.qubits := by
  intro L
  induction L with
  | nil => intro m _ A op B h; simp at h
  | cons x L ih =>
    intro m h A op B hL hp q hq
    simp only [firstB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      rcases h1 with h1 | h1
      · rw [hp] at h1; exact absurd h1 (by decide)
      · exact ⟨h1 q hq, by simp⟩
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨i1, i2⟩ := ih _ h2 A op B hL hp q hq
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at i1
      refine ⟨i1.1, fun op' hop' => ?_⟩
      rcases List.mem_cons.mp hop' with rfl | h'
      · intro hqa
        have := (testBit_maskOf_iff op'.qubits q.val).mpr ⟨q, hqa, rfl⟩
        rw [i1.2] at this; exact absurd this (by decide)
      · exact i2 op' h'

theorem prepFirst_of (L : List (Op n)) (h : firstB Op.isPrep 0 L = true) : PrepFirst L :=
  fun A op B hL hp q hq => (firstB_sound _ L 0 h A op B hL hp q hq).2

theorem measLast_of (L : List (Op n)) (h : firstB Op.isMeas 0 L.reverse = true) : MeasLast L := by
  intro A op B hL hp q hq op' hop'
  have hr : L.reverse = B.reverse ++ op :: A.reverse := by rw [hL]; simp
  exact (firstB_sound _ _ 0 h B.reverse op A.reverse hr hp q hq).2 op' (List.mem_reverse.mpr hop')

/-! ## The sign -/

/-- the sign picked up along a list -/
def phaseL : List (Op n) → Pat n × Pat n → ZMod 2
  | [], _ => 0
  | op :: ops, v => op.sg v.1 v.2 + phaseL ops (op.fwd v)

lemma phaseL_append (A B : List (Op n)) (v : Pat n × Pat n) :
    phaseL (A ++ B) v = phaseL A v + phaseL B (propPat A v) := by
  induction A generalizing v with
  | nil => simp [phaseL, propPat]
  | cons op A ih => simp only [List.cons_append, phaseL, ih, propPat_cons]; ring

lemma fwd_avoid (op : Op n) (q : Fin n) (hq : q ∉ op.qubits) (v : Pat n × Pat n) :
    (op.fwd v).1 q = v.1 q ∧ (op.fwd v).2 q = v.2 q := by
  have := propPat_avoid [op] q (by simpa using hq) v
  simpa [propPat] using this

theorem phaseL_zero : ∀ (L : List (Op n)), PrepFirst L → MeasLast L → ∀ v : Pat n × Pat n,
    (∀ op ∈ L, op.isPrep = true → ∀ q ∈ op.qubits, v.1 q = 0) →
    (∀ op ∈ L, op.isMeas = true → ∀ q ∈ op.qubits, (propPat L v).1 q = 0) → phaseL L v = 0 := by
  intro L
  induction L with
  | nil => intros; rfl
  | cons op ops ih =>
    intro hP hM v h1 h2
    have hP' : PrepFirst ops := fun A o B hL hp q hq o' ho' =>
      hP (op :: A) o B (by rw [hL]; rfl) hp q hq o' (List.mem_cons_of_mem _ ho')
    have hM' : MeasLast ops := fun A o B hL hp q hq o' ho' =>
      hM (op :: A) o B (by rw [hL]; rfl) hp q hq o' ho'
    have hsg : op.sg v.1 v.2 = 0 := by
      cases op with
      | prepX q =>
        simp only [Op.sg]
        rw [h1 (Op.prepX q) (by simp) rfl q (by simp [Op.qubits]), zero_mul]
      | measX q =>
        simp only [Op.sg]
        have hq := h2 (Op.measX q) (by simp) rfl q (by simp [Op.qubits])
        rw [propPat_cons] at hq
        have hav := (propPat_avoid ops q (fun o ho => hM [] _ ops rfl rfl q (by simp [Op.qubits])
          o ho) ((Op.measX q).fwd v)).1
        rw [hav] at hq
        simp only [Op.fwd, Op.fx, Function.update_self] at hq
        rw [hq, mul_zero]
      | _ => rfl
    simp only [phaseL, hsg, zero_add]
    refine ih hP' hM' _ (fun o ho hp q hq => ?_) (fun o ho hp q hq => ?_)
    · have hno : q ∉ op.qubits := by
        obtain ⟨A, B, hAB⟩ := List.append_of_mem ho
        exact hP (op :: A) o B (by rw [hAB]; rfl) hp q hq op (by simp)
      rw [(fwd_avoid op q hno v).1]
      exact h1 o (List.mem_cons_of_mem _ ho) hp q hq
    · exact h2 o (List.mem_cons_of_mem _ ho) hp q hq

/-! ## From the circuit to its list of operations -/

lemma phase_eq_phaseL (C : Circuit n) (f0 : Pat n × Pat n) :
    ∀ k ≤ C.locs.length, phase C (fun _ => 0) f0 k = phaseL (C.locs.take k) f0 := by
  intro k hk
  induction k with
  | zero => simp [phase, phaseL]
  | succ k ih =>
    have hlt : k < C.locs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, phaseL_append,
      ← ih (by omega)]
    have hfr : frame C (fun _ => 0) f0 k = propPat (C.locs.take k) f0 := by
      rw [frame_eq_frameL_aux C.locs C rfl _ f0 k (by omega), frameL_zero_ins]
    simp only [phase, hlt, dif_pos, phaseL, Prod.snd_zero, dot_zero_left, add_zero, hfr]
    rfl

lemma phaseL_filter (L : List (Op n)) (v : Pat n × Pat n) :
    phaseL L v = phaseL (L.filter fun op => !isIdleOp op) v := by
  induction L generalizing v with
  | nil => rfl
  | cons op L ih =>
    rw [List.filter_cons]
    cases op with
    | idle q =>
      rw [if_neg (by simp [isIdleOp]), phaseL, ih]
      simp [Op.sg, Op.fwd, Op.fx, Op.fz]
    | _ => rw [if_pos (by simp [isIdleOp]), phaseL, phaseL, ih]

lemma propPat_filter (L : List (Op n)) (v : Pat n × Pat n) :
    propPat L v = propPat (L.filter fun op => !isIdleOp op) v := by
  induction L generalizing v with
  | nil => rfl
  | cons op L ih =>
    rw [List.filter_cons]
    cases op with
    | idle q =>
      rw [if_neg (by simp [isIdleOp]), propPat_cons, ih]
      simp [Op.fwd, Op.fx, Op.fz]
    | _ => rw [if_pos (by simp [isIdleOp]), propPat_cons, propPat_cons, ih]

/-- **Detectors from propagation.** -/
theorem detector_of_prop (C : Circuit n) (hC : CXOk C) (hP : PrepFirst (opsOf C))
    (hM : MeasLast (opsOf C)) (z w : Pat n) (hprop : propPat (opsOf C) (0, z) = (0, w))
    {E : Type*} [Fintype E] (e0 : E → ℂ) (r : Pat n) (e : E)
    (hne : irun C (init e0) C.locs.length r e ≠ 0) : dot w r = 0 := by
  have hloc : propPat C.locs (0, z) = (0, w) := by
    rw [propPat_filter, locs_filter, ← propPat_filter, hprop]
  apply detector C hC z w
  · rw [frame_eq_frameL, frameL_zero_ins, hloc]
  · rw [phase_eq_phaseL C _ _ le_rfl, List.take_of_length_le le_rfl, phaseL_filter, locs_filter,
      ← phaseL_filter]
    exact phaseL_zero _ hP hM _ (fun _ _ _ _ _ => rfl)
      (fun _ _ _ q _ => by rw [hprop]; rfl)
  · exact hne

end L2

end Q

end FTQC
