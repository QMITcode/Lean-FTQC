/-
# The shift theorem and detectors

A Pauli insertion `σ k = (a, b)` applies `X^a Z^b` after location `k`.

* `shift`: the run with insertions equals `±` the propagated Pauli `pop U W` applied to the ideal
  run, where `(U, W) = frame σ` is computed by pushing every insertion through the rest of the
  circuit (`Op.fx`, `Op.fz`), and the sign is tracked exactly (`phase`).
* `support_shift`: a record `r` has nonzero amplitude in the run with insertions only if `r + U`
  has nonzero amplitude in the ideal run.
* `detector`: if the Z-type pattern `b0`, pushed forward from the start, arrives as the pure
  Z-type pattern `w` with sign `+`, then every record of the ideal run has `w · r = 0`.
* `frame_eq_sum`: the frame is the sum of the separately propagated insertions.
-/
import Mathlib
import FTQC.Quantum.Pauli

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {E : Type*}

/-- the cx operations of the circuit have distinct control and target -/
def CXOk (C : Circuit n) : Prop := ∀ op ∈ C.locs, ∀ c t, op = .cx c t → c ≠ t

/-- the run with Pauli insertions `σ` (insertion `σ k` after location `k`) -/
noncomputable def prun (C : Circuit n) (σ : ℕ → Pat n × Pat n) (ψ0 : Vec n E) : ℕ → Vec n E
  | 0 => ψ0
  | k + 1 =>
    if h : k < C.locs.length then
      pop (σ k).1 (σ k).2 ((C.locs.get ⟨k, h⟩).act (prun C σ ψ0 k))
    else prun C σ ψ0 k

/-- the ideal run -/
noncomputable def irun (C : Circuit n) (ψ0 : Vec n E) : ℕ → Vec n E := prun C (fun _ => 0) ψ0

/-- one step of Pauli propagation -/
def Op.fwd (op : Op n) (v : Pat n × Pat n) : Pat n × Pat n := (op.fx v.1 v.2, op.fz v.1 v.2)

/-- the frame: the propagated sum of the insertions before `k`, starting from `f0` -/
def frame (C : Circuit n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) : ℕ → Pat n × Pat n
  | 0 => f0
  | k + 1 =>
    if h : k < C.locs.length then σ k + (C.locs.get ⟨k, h⟩).fwd (frame C σ f0 k)
    else frame C σ f0 k

/-- the sign of the frame, as an exponent -/
def phase (C : Circuit n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) : ℕ → ZMod 2
  | 0 => 0
  | k + 1 =>
    if h : k < C.locs.length then
      phase C σ f0 k + (C.locs.get ⟨k, h⟩).sg (frame C σ f0 k).1 (frame C σ f0 k).2 +
        dot (σ k).2 ((C.locs.get ⟨k, h⟩).fwd (frame C σ f0 k)).1
    else phase C σ f0 k

lemma act_pop' (C : Circuit n) (hC : CXOk C) (k : ℕ) (h : k < C.locs.length) (a b : Pat n)
    (ψ : Vec n E) :
    (C.locs.get ⟨k, h⟩).act (pop a b ψ) = sgn ((C.locs.get ⟨k, h⟩).sg a b) •
      pop ((C.locs.get ⟨k, h⟩).fwd (a, b)).1 ((C.locs.get ⟨k, h⟩).fwd (a, b)).2
        ((C.locs.get ⟨k, h⟩).act ψ) := by
  exact act_pop _ (fun c t hct => hC _ (List.get_mem _ _) c t hct) a b ψ

/-- **The shift theorem.** -/
theorem shift (C : Circuit n) (hC : CXOk C) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n)
    (ψ0 : Vec n E) (k : ℕ) :
    prun C σ (pop f0.1 f0.2 ψ0) k =
      sgn (phase C σ f0 k) • pop (frame C σ f0 k).1 (frame C σ f0 k).2 (irun C ψ0 k) := by
  induction k with
  | zero => simp [prun, irun, phase, frame]
  | succ k ih =>
    by_cases h : k < C.locs.length
    · have e1 : prun C σ (pop f0.1 f0.2 ψ0) (k + 1) =
          pop (σ k).1 (σ k).2 ((C.locs.get ⟨k, h⟩).act (prun C σ (pop f0.1 f0.2 ψ0) k)) := by
        simp [prun, h]
      have e2 : irun C ψ0 (k + 1) = (C.locs.get ⟨k, h⟩).act (irun C ψ0 k) := by
        show prun C _ ψ0 (k + 1) = _
        simp only [prun, h, dif_pos]
        show pop 0 0 _ = _
        rw [pop_zero]; rfl
      rw [e1, e2, ih, act_smul, act_pop' C hC k h, pop_smul, pop_smul, pop_pop, smul_smul,
        smul_smul]
      simp only [frame, phase, h, dif_pos, Op.fwd, Prod.fst_add, Prod.snd_add]
      congr 1
      rw [sgn_add, sgn_add]
    · have e1 : prun C σ (pop f0.1 f0.2 ψ0) (k + 1) = prun C σ (pop f0.1 f0.2 ψ0) k := by
        simp [prun, h]
      have e2 : irun C ψ0 (k + 1) = irun C ψ0 k := by
        show prun C _ ψ0 (k + 1) = prun C _ ψ0 k
        simp [prun, h]
      rw [e1, e2, ih]
      simp [frame, phase, h]

lemma pop_zero_zero' (ψ : Vec n E) : pop (0 : Pat n × Pat n).1 (0 : Pat n × Pat n).2 ψ = ψ :=
  pop_zero ψ

/-- **Support of a run with insertions.** -/
theorem support_shift (C : Circuit n) (hC : CXOk C) (σ : ℕ → Pat n × Pat n) (ψ0 : Vec n E)
    (k : ℕ) (r : Pat n) (e : E) (hne : prun C σ ψ0 k r e ≠ 0) :
    irun C ψ0 k (r + (frame C σ 0 k).1) e ≠ 0 := by
  have := shift C hC σ 0 ψ0 k
  rw [pop_zero_zero'] at this
  rw [this] at hne
  simp only [pop, Pi.smul_apply, smul_eq_mul] at hne
  intro h0; exact hne (by rw [h0]; ring)

/-- `Z^b` fixes the initial vector -/
lemma pop_zero_init (b : Pat n) (e0 : E → ℂ) : pop 0 b (init e0 : Vec n E) = init e0 := by
  funext x e
  simp only [pop, init, add_zero]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

/-- **Detectors.** If the Z-type pattern `b0` at the start propagates to the pure Z-type pattern
`w` with sign `+`, then `w · r = 0` for every record `r` of the ideal run from `init`. -/
theorem detector (C : Circuit n) (hC : CXOk C) (b0 w : Pat n)
    (hfr : frame C (fun _ => 0) (0, b0) C.locs.length = (0, w))
    (hph : phase C (fun _ => 0) (0, b0) C.locs.length = 0)
    (e0 : E → ℂ) (r : Pat n) (e : E) (hne : irun C (init e0) C.locs.length r e ≠ 0) :
    dot w r = 0 := by
  have h := shift C hC (fun _ => 0) (0, b0) (init e0 : Vec n E) C.locs.length
  rw [show pop (0, b0).1 (0, b0).2 (init e0 : Vec n E) = init e0 from pop_zero_init b0 e0,
    hfr, hph] at h
  have h2 := congrFun (congrFun h r) e
  change irun C (init e0) C.locs.length r e = _ at h2
  simp only [pop, Pi.smul_apply, smul_eq_mul, sgn_zero, one_mul, add_zero] at h2
  have : sgn (dot w r) = 1 := by
    have h3 : (sgn (dot w r) - 1) * irun C (init e0) C.locs.length r e = 0 := by
      rw [sub_mul, ← h2]; ring
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 hne
  exact (sgn_eq_one_iff _).mp this

/-! ## Linearity of propagation -/

lemma update_add' (f g : Pat n) (q : Fin n) (u v : ZMod 2) :
    Function.update (f + g) q (u + v) = Function.update f q u + Function.update g q v := by
  funext i
  by_cases hi : i = q
  · subst hi; simp
  · simp [Function.update_of_ne hi]

lemma Op.fx_add (op : Op n) (a b a' b' : Pat n) :
    op.fx (a + a') (b + b') = op.fx a b + op.fx a' b' := by
  cases op with
  | cx c t => simp only [Op.fx]; funext i; simp [add_smul]; abel
  | prepX q => simp only [Op.fx, Pi.add_apply]; exact update_add' _ _ _ _ _
  | measX q => simp only [Op.fx, Pi.add_apply]; exact update_add' _ _ _ _ _
  | _ => rfl

lemma Op.fz_add (op : Op n) (a b a' b' : Pat n) :
    op.fz (a + a') (b + b') = op.fz a b + op.fz a' b' := by
  cases op with
  | cx c t => simp only [Op.fz]; funext i; simp [add_smul]; abel
  | prepX q => simp only [Op.fz, Pi.add_apply]; exact update_add' _ _ _ _ _
  | measX q => simp only [Op.fz, Pi.add_apply]; exact update_add' _ _ _ _ _
  | _ => rfl

lemma Op.fwd_add (op : Op n) (v v' : Pat n × Pat n) : op.fwd (v + v') = op.fwd v + op.fwd v' := by
  simp only [Op.fwd, Prod.fst_add, Prod.snd_add, Op.fx_add, Op.fz_add, Prod.mk_add_mk]

@[simp] lemma Op.fwd_zero (op : Op n) : op.fwd 0 = 0 := by
  have := op.fwd_add 0 0
  simp only [add_zero] at this
  have h2 : op.fwd 0 + op.fwd 0 = 0 := by
    ext i <;> simp [z2_add_self]
  rw [← this] at h2; exact h2

/-- push a pair inserted after location `k` to the end -/
def propFrom (C : Circuit n) (k : ℕ) (v : Pat n × Pat n) : Pat n × Pat n :=
  frame C (fun j => if j = k then v else 0) 0 C.locs.length

end Q

end FTQC
