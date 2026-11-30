/-
# Extended tick-level Clifford + `|T⟩` circuits, live-qubit footprint, shift theorem, and bitmask checks

* `OpH`, `CircuitH`, `CircuitH.Valid`, `CircuitH.liveQubitsAt`, `CircuitH.peakLiveQubits`:
  tick-level circuits with `{prepZ, prepX, prepT, hGate, sGate, sdgGate, xGate, zGate, cx, idle, measZ, measX}`.
  Retired (measured) qubits generate no idles and leave the live-qubit count while retaining
  their immutable classical record bit in `Pat n`.
* `OpH.act`, `OpH.invAct`: unitary ideal step and explicit two-sided inverse (`irunH`, `irunInvH`).
* `shiftH`, `detectorH`, `runKH_mem_span`, `nsq_runKH`: Pauli-frame shift (`ZMod 4` phase),
  Z-type detectors, and arbitrary local-isometry expansion.
* `CheckH` (`stepNH`, `iterNH`, `detsOKH`, `detsOKH_sound`): computable bitmask propagation
  using `Fin 4` phase counters for fast kernel reduction.
-/
import Mathlib
import FTQC.HighRate.PauliZ4

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Extended Operations and Circuits -/

/-- Extended gate set: CSS primitives plus Hadamard, Phase (`S`, `S†`), `X`, `Z`, and fresh `|T⟩` preparation. -/
inductive OpH (n : ℕ) where
  | prepZ (q : Fin n)
  | prepX (q : Fin n)
  | prepT (q : Fin n)
  | hGate (q : Fin n)
  | sGate (q : Fin n)
  | sdgGate (q : Fin n)
  | xGate (q : Fin n)
  | zGate (q : Fin n)
  | cx (c t : Fin n)
  | idle (q : Fin n)
  | measZ (q : Fin n)
  | measX (q : Fin n)
  deriving DecidableEq, Repr

namespace OpH
variable {n : ℕ}

def qubits : OpH n → List (Fin n)
  | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q | idle q
    | measZ q | measX q => [q]
  | cx c t => [c, t]

def isPrep : OpH n → Bool
  | prepZ _ | prepX _ | prepT _ => true
  | _ => false

def isMeas : OpH n → Bool
  | measZ _ | measX _ => true
  | _ => false

def isPrepT : OpH n → Bool
  | prepT _ => true
  | _ => false

end OpH

/-- A tick-level extended circuit on `n` classical record slots / physical qubits. -/
structure CircuitH (n : ℕ) where
  ticks : List (List (OpH n))

namespace CircuitH
variable {n : ℕ}

def touched (tk : List (OpH n)) : List (Fin n) := tk.flatMap OpH.qubits

def preppedBefore (C : CircuitH n) (k : ℕ) : List (Fin n) :=
  ((C.ticks.take k).flatten.filter OpH.isPrep).flatMap OpH.qubits

def measuredBefore (C : CircuitH n) (k : ℕ) : List (Fin n) :=
  ((C.ticks.take k).flatten.filter OpH.isMeas).flatMap OpH.qubits

def liveQubitsAt (C : CircuitH n) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun q =>
    q ∈ C.preppedBefore k ∧ q ∉ C.measuredBefore k

def peakLiveQubits (C : CircuitH n) : ℕ :=
  (List.range (C.ticks.length + 1)).foldl (fun m k => max m (C.liveQubitsAt k).card) 0

def idles (C : CircuitH n) (k : ℕ) (tk : List (OpH n)) : List (OpH n) :=
  ((List.finRange n).filter fun q =>
      q ∈ C.preppedBefore k ∧ q ∉ C.measuredBefore k ∧ q ∉ touched tk).map OpH.idle

def locs (C : CircuitH n) : List (OpH n) :=
  (C.ticks.zipIdx.map fun (tk, k) => tk ++ C.idles k tk).flatten

def Valid (C : CircuitH n) : Prop :=
  (∀ tk ∈ C.ticks, (touched tk).Nodup) ∧
  ((C.ticks.flatten.filter OpH.isPrep).flatMap OpH.qubits).Perm (List.finRange n) ∧
  ((C.ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits).Perm (List.finRange n) ∧
  (∀ p ∈ C.ticks.zipIdx, ∀ op ∈ p.1, ∀ q ∈ op.qubits,
      (op.isPrep = false → q ∈ C.preppedBefore p.2) ∧ q ∉ C.measuredBefore p.2)

instance decidableValid (C : CircuitH n) : Decidable C.Valid := by
  unfold Valid
  infer_instance

end CircuitH

/-! ## Ideal quantum action and explicit inverse -/

namespace OpH
variable {n : ℕ} {E : Type*}

noncomputable def act : OpH n → Vec n E → Vec n E
  | .prepZ _ => id
  | .prepX q => hadamard q
  | .prepT q => fun ψ => tPhase q (hadamard q ψ)
  | .hGate q => hadamard q
  | .sGate q => sPhase q
  | .sdgGate q => sdgPhase q
  | .xGate q => xOp q
  | .zGate q => zOp q
  | .cx c t => fun ψ x e => ψ (cxmap c t x) e
  | .idle _ => id
  | .measZ _ => id
  | .measX q => hadamard q

noncomputable def invAct : OpH n → Vec n E → Vec n E
  | .prepZ _ => id
  | .prepX q => hadamard q
  | .prepT q => fun ψ => hadamard q (tPhaseInv q ψ)
  | .hGate q => hadamard q
  | .sGate q => sdgPhase q
  | .sdgGate q => sPhase q
  | .xGate q => xOp q
  | .zGate q => zOp q
  | .cx c t => fun ψ x e => ψ (cxmap c t x) e
  | .idle _ => id
  | .measZ _ => id
  | .measX q => hadamard q

lemma act_invAct (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t) (ψ : Vec n E) :
    op.act (op.invAct ψ) = ψ := by
  cases op with
  | prepZ q => rfl
  | prepX q => exact hadamard_inv q ψ
  | prepT q => simp only [act, invAct]; rw [hadamard_inv, tPhase_tPhaseInv]
  | hGate q => exact hadamard_inv q ψ
  | sGate q => exact sPhase_sdgPhase q ψ
  | sdgGate q => exact sdgPhase_sPhase q ψ
  | xGate q => exact xOp_xOp q ψ
  | zGate q => exact zOp_zOp q ψ
  | cx c t =>
    funext x e; simp only [act, invAct]; rw [cxmap_cxmap c t (hop c t rfl)]
  | idle q => rfl
  | measZ q => rfl
  | measX q => exact hadamard_inv q ψ

lemma invAct_act (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t) (ψ : Vec n E) :
    op.invAct (op.act ψ) = ψ := by
  cases op with
  | prepZ q => rfl
  | prepX q => exact hadamard_inv q ψ
  | prepT q => simp only [act, invAct]; rw [tPhaseInv_tPhase, hadamard_inv]
  | hGate q => exact hadamard_inv q ψ
  | sGate q => exact sdgPhase_sPhase q ψ
  | sdgGate q => exact sPhase_sdgPhase q ψ
  | xGate q => exact xOp_xOp q ψ
  | zGate q => exact zOp_zOp q ψ
  | cx c t =>
    funext x e; simp only [act, invAct]; rw [cxmap_cxmap c t (hop c t rfl)]
  | idle q => rfl
  | measZ q => rfl
  | measX q => exact hadamard_inv q ψ

lemma act_smul (op : OpH n) (c : ℂ) (ψ : Vec n E) : op.act (c • ψ) = c • op.act ψ := by
  cases op <;> funext x e <;> simp [act, hadamard, tPhase, sPhase, sdgPhase, xOp, zOp] <;> ring

lemma act_add (op : OpH n) (ψ φ : Vec n E) : op.act (ψ + φ) = op.act ψ + op.act φ := by
  cases op <;> funext x e <;>
    simp [act, hadamard, tPhase, sPhase, sdgPhase, xOp, zOp] <;>
    (try split_ifs) <;> ring

lemma invAct_smul (op : OpH n) (c : ℂ) (ψ : Vec n E) : op.invAct (c • ψ) = c • op.invAct ψ := by
  cases op <;> funext x e <;> simp [invAct, hadamard, tPhaseInv, sPhase, sdgPhase, xOp, zOp] <;> ring

lemma invAct_add (op : OpH n) (ψ φ : Vec n E) :
    op.invAct (ψ + φ) = op.invAct ψ + op.invAct φ := by
  cases op <;> funext x e <;>
    simp [invAct, hadamard, tPhaseInv, sPhase, sdgPhase, xOp, zOp] <;>
    (try split_ifs) <;> ring

lemma nsq_act [Fintype E] (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t) (ψ : Vec n E) :
    nsq (op.act ψ) = nsq ψ := by
  cases op with
  | prepZ _ | idle _ | measZ _ => rfl
  | prepX q | hGate q | measX q => exact nsq_hadamard q ψ
  | prepT q => simp only [act]; rw [nsq_tPhase, nsq_hadamard]
  | sGate q => exact nsq_sPhase q ψ
  | sdgGate q => exact nsq_sdgPhase q ψ
  | xGate q => exact nsq_xOp q ψ
  | zGate q => exact nsq_zOp q ψ
  | cx c t => exact nsq_cx c t (hop c t rfl) ψ

lemma nsq_invAct [Fintype E] (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t) (ψ : Vec n E) :
    nsq (op.invAct ψ) = nsq ψ := by
  cases op with
  | prepZ _ | idle _ | measZ _ => rfl
  | prepX q | hGate q | measX q => exact nsq_hadamard q ψ
  | prepT q => simp only [invAct]; rw [nsq_hadamard, nsq_tPhaseInv]
  | sGate q => exact nsq_sdgPhase q ψ
  | sdgGate q => exact nsq_sPhase q ψ
  | xGate q => exact nsq_xOp q ψ
  | zGate q => exact nsq_zOp q ψ
  | cx c t => exact nsq_cx c t (hop c t rfl) ψ

lemma act_lift (op : OpH n) (s : Vec n Unit) (φ : E → ℂ) :
    op.act (Q.lift s φ) = Q.lift (op.act s) φ := by
  cases op <;> funext x e <;>
    simp [act, Q.lift, hadamard, tPhase, sPhase, sdgPhase, xOp, zOp] <;>
    (try split_ifs) <;> ring

lemma invAct_lift (op : OpH n) (s : Vec n Unit) (φ : E → ℂ) :
    op.invAct (Q.lift s φ) = Q.lift (op.invAct s) φ := by
  cases op <;> funext x e <;>
    simp [invAct, Q.lift, hadamard, tPhaseInv, sPhase, sdgPhase, xOp, zOp] <;>
    (try split_ifs) <;> ring

/-! ## Pauli propagation rules (`ZMod 4` phase) -/

def fx : OpH n → Pat n → Pat n → Pat n
  | .cx c t, a, _ => a + a c • single t
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b => Function.update a q (b q)
  | _, a, _ => a

def fz : OpH n → Pat n → Pat n → Pat n
  | .cx c t, _, b => b + b t • single c
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b => Function.update b q (a q)
  | .sGate q, a, b | .sdgGate q, a, b => b + a q • single q
  | _, _, b => b

def sg4 : OpH n → Pat n → Pat n → ZMod 4
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b => z2To4 (a q * b q)
  | .sGate q, a, _ => if a q = 0 then 0 else 1
  | .sdgGate q, a, _ => if a q = 0 then 0 else 3
  | .xGate q, _, b => z2To4 (b q)
  | .zGate q, a, _ => z2To4 (a q)
  | _, _, _ => 0

def fwd (op : OpH n) (v : Pat n × Pat n) : Pat n × Pat n := (op.fx v.1 v.2, op.fz v.1 v.2)

def OK (op : OpH n) (a b : Pat n) : Prop := ∀ q, op = .prepT q → a q = 0 ∧ b q = 0

lemma fx_add (op : OpH n) (a b a' b' : Pat n) :
    op.fx (a + a') (b + b') = op.fx a b + op.fx a' b' := by
  cases op with
  | cx c t => simp only [fx]; funext i; simp [add_smul]; abel
  | prepX q | hGate q | measX q => simp only [fx, Pi.add_apply]; exact update_add' _ _ _ _ _
  | _ => rfl

lemma fz_add (op : OpH n) (a b a' b' : Pat n) :
    op.fz (a + a') (b + b') = op.fz a b + op.fz a' b' := by
  cases op with
  | cx c t => simp only [fz]; funext i; simp [add_smul]; abel
  | prepX q | hGate q | measX q => simp only [fz, Pi.add_apply]; exact update_add' _ _ _ _ _
  | sGate q | sdgGate q => simp only [fz, Pi.add_apply]; funext i; simp [add_smul]; abel
  | _ => rfl

lemma fwd_add (op : OpH n) (v v' : Pat n × Pat n) : op.fwd (v + v') = op.fwd v + op.fwd v' := by
  simp only [fwd, Prod.fst_add, Prod.snd_add, fx_add, fz_add, Prod.mk_add_mk]

@[simp] lemma fwd_zero (op : OpH n) : op.fwd 0 = 0 := by
  have h1 := op.fwd_add 0 0
  simp only [add_zero] at h1
  have h2 : op.fwd 0 + op.fwd 0 = 0 := by ext i <;> simp [z2_add_self]
  rw [← h1] at h2; exact h2

lemma act_pop (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t)
    {a b : Pat n} (hok : op.OK a b) (ψ : Vec n E) :
    op.act (pop a b ψ) = iPow (op.sg4 a b) • pop (op.fx a b) (op.fz a b) (op.act ψ) := by
  cases op with
  | prepZ _ | idle _ | measZ _ => simp [act, sg4, fx, fz]
  | prepX q | hGate q | measX q =>
    simp only [act, sg4, fx, fz, iPow_z2To4]
    exact hadamard_pop q a b ψ
  | prepT q =>
    obtain ⟨ha, hb⟩ := hok q rfl
    simp only [act, sg4, fx, fz, iPow_zero, one_smul]
    exact prepT_pop_of_unocc q a b ha hb ψ
  | sGate q => simp only [act, sg4, fx, fz]; exact sPhase_pop q a b ψ
  | sdgGate q => simp only [act, sg4, fx, fz]; exact sdgPhase_pop q a b ψ
  | xGate q => simp only [act, sg4, fx, fz]; exact xOp_pop q a b ψ
  | zGate q => simp only [act, sg4, fx, fz]; exact zOp_pop q a b ψ
  | cx c t =>
    simp only [act, sg4, fx, fz, iPow_zero, one_smul]
    exact act_pop_cx c t (hop c t rfl) a b ψ

end OpH

/-! ## Noisy runs, ideal runs, inverses, and shift theorem -/

variable {n : ℕ} {E : Type*}

def CXOkH (C : CircuitH n) : Prop := ∀ op ∈ C.locs, ∀ c t, op = .cx c t → c ≠ t

abbrev LocH (C : CircuitH n) := Fin C.locs.length

abbrev AdversaryH (C : CircuitH n) (E : Type*) := Finset (LocH C) → LocH C → LocalOp n E

def AdversaryH.Valid {C : CircuitH n} [Fintype E] (adv : AdversaryH C E) : Prop :=
  ∀ F ℓ, (adv F ℓ).A = (C.locs.get ℓ).qubits.toFinset ∧ (adv F ℓ).Isometric

noncomputable def stepKH (C : CircuitH n) [Fintype E] (adv : AdversaryH C E)
    (F : Finset (LocH C)) (k : ℕ) (ψ : Vec n E) : Vec n E :=
  if h : k < C.locs.length then
    let ψ' := (C.locs.get ⟨k, h⟩).act ψ
    if (⟨k, h⟩ : LocH C) ∈ F then (adv F ⟨k, h⟩).act ψ' else ψ'
  else ψ

noncomputable def runKH (C : CircuitH n) [Fintype E] (adv : AdversaryH C E)
    (F : Finset (LocH C)) (ψ0 : Vec n E) : ℕ → Vec n E
  | 0 => ψ0
  | k + 1 => stepKH C adv F k (runKH C adv F ψ0 k)

noncomputable def prunH (C : CircuitH n) (σ : ℕ → Pat n × Pat n) (ψ0 : Vec n E) : ℕ → Vec n E
  | 0 => ψ0
  | k + 1 =>
    if h : k < C.locs.length then
      pop (σ k).1 (σ k).2 ((C.locs.get ⟨k, h⟩).act (prunH C σ ψ0 k))
    else prunH C σ ψ0 k

noncomputable def irunH (C : CircuitH n) (ψ0 : Vec n E) : ℕ → Vec n E :=
  prunH C (fun _ => 0) ψ0

noncomputable def irunInvH (C : CircuitH n) (ψ : Vec n E) : ℕ → Vec n E
  | 0 => ψ
  | k + 1 =>
    if h : k < C.locs.length then irunInvH C ((C.locs.get ⟨k, h⟩).invAct ψ) k
    else irunInvH C ψ k

lemma irunH_succ (C : CircuitH n) (ψ0 : Vec n E) (k : ℕ) :
    irunH C ψ0 (k + 1) =
      if h : k < C.locs.length then (C.locs.get ⟨k, h⟩).act (irunH C ψ0 k) else irunH C ψ0 k := by
  show prunH C (fun _ => 0) ψ0 (k + 1) = _
  simp only [prunH]
  split_ifs
  · exact pop_zero _
  · rfl

lemma irunH_irunInvH (C : CircuitH n) (hC : CXOkH C) (ψ : Vec n E) (k : ℕ) :
    irunH C (irunInvH C ψ k) k = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [irunH_succ]
    simp only [irunInvH]
    split_ifs with h
    · rw [ih]
      exact (C.locs.get ⟨k, h⟩).act_invAct (fun c t hct => hC _ (List.get_mem _ _) c t hct) ψ
    · exact ih ψ

lemma irunInvH_irunH (C : CircuitH n) (hC : CXOkH C) (ψ : Vec n E) (k : ℕ) :
    irunInvH C (irunH C ψ k) k = ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [irunH_succ]
    simp only [irunInvH]
    split_ifs with h
    · rw [(C.locs.get ⟨k, h⟩).invAct_act (fun c t hct => hC _ (List.get_mem _ _) c t hct) _]
      exact ih _
    · exact ih _

lemma nsq_irunInvH [Fintype E] (C : CircuitH n) (hC : CXOkH C) (ψ : Vec n E) (k : ℕ) :
    nsq (irunInvH C ψ k) = nsq ψ := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    simp only [irunInvH]
    split_ifs with h
    · rw [ih]
      exact (C.locs.get ⟨k, h⟩).nsq_invAct (fun c t hct => hC _ (List.get_mem _ _) c t hct) ψ
    · exact ih ψ

lemma irunInvH_lift (C : CircuitH n) (s : Vec n Unit) (φ : E → ℂ) (k : ℕ) :
    irunInvH C (Q.lift s φ) k = Q.lift (irunInvH C s k) φ := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [irunInvH]
    split_ifs with h
    · rw [OpH.invAct_lift, ih]
    · exact ih s

lemma lift_add (s t : Vec n Unit) (φ : E → ℂ) :
    Q.lift (s + t) φ = Q.lift s φ + Q.lift t φ := by
  funext x e; simp [Q.lift]; ring

lemma irunInvH_add (C : CircuitH n) (ψ φ : Vec n E) (k : ℕ) :
    irunInvH C (ψ + φ) k = irunInvH C ψ k + irunInvH C φ k := by
  induction k generalizing ψ φ with
  | zero => rfl
  | succ k ih =>
    simp only [irunInvH]
    split_ifs with h
    · rw [OpH.invAct_add, ih]
    · exact ih ψ φ

lemma irunInvH_smul (C : CircuitH n) (c : ℂ) (ψ : Vec n E) (k : ℕ) :
    irunInvH C (c • ψ) k = c • irunInvH C ψ k := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    simp only [irunInvH]
    split_ifs with h
    · rw [OpH.invAct_smul, ih]
    · exact ih ψ

noncomputable def finalH (C : CircuitH n) [Fintype E] (adv : AdversaryH C E)
    (F : Finset (LocH C)) (e0 : E → ℂ) : Vec n E :=
  runKH C adv F (init e0) C.locs.length

noncomputable def recProbH (C : CircuitH n) [Fintype E] (adv : AdversaryH C E)
    (F : Finset (LocH C)) (e0 : E → ℂ) (r : Pat n) : ℝ :=
  ∑ e, ‖finalH C adv F e0 r e‖ ^ 2

def NoiseLSH (C : CircuitH n) (P : Finset (LocH C) → ℝ) (p : ℝ) : Prop :=
  (∀ F, 0 ≤ P F) ∧ CoverAlgebra.LS P (fun _ => p)

def EnvNormalizedH {C : CircuitH n} [Fintype E] (env0 : Finset (LocH C) → E → ℂ) : Prop :=
  ∀ F, ∑ e, ‖env0 F e‖ ^ 2 = 1

/-! ## `AllowedH`, span theorem, norm preservation, and `shiftH` -/

def AllowedH (C : CircuitH n) (F : Finset (LocH C)) (σ : ℕ → Pat n × Pat n) : Prop :=
  ∀ k, (∀ h : k < C.locs.length, (⟨k, h⟩ : LocH C) ∉ F → σ k = 0) ∧
    (C.locs.length ≤ k → σ k = 0) ∧
    (∀ h : k < C.locs.length, (σ k).1 ∈ supported (C.locs.get ⟨k, h⟩).qubits.toFinset ∧
      (σ k).2 ∈ supported (C.locs.get ⟨k, h⟩).qubits.toFinset)

lemma prunH_congr (C : CircuitH n) (σ τ : ℕ → Pat n × Pat n) (ψ0 : Vec n E) (k : ℕ)
    (h : ∀ j < k, σ j = τ j) : prunH C σ ψ0 k = prunH C τ ψ0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prunH]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

lemma stepKH_add [Fintype E] (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C))
    (k : ℕ) (ψ φ : Vec n E) :
    stepKH C adv F k (ψ + φ) = stepKH C adv F k ψ + stepKH C adv F k φ := by
  simp only [stepKH]
  split_ifs <;> simp [OpH.act_add, localOp_add]

lemma stepKH_smul [Fintype E] (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C))
    (k : ℕ) (c : ℂ) (ψ : Vec n E) :
    stepKH C adv F k (c • ψ) = c • stepKH C adv F k ψ := by
  simp only [stepKH]
  split_ifs <;> simp [OpH.act_smul, localOp_smul]

noncomputable def stepLH (C : CircuitH n) [Fintype E] (adv : AdversaryH C E)
    (F : Finset (LocH C)) (k : ℕ) : Vec n E →ₗ[ℂ] Vec n E where
  toFun := stepKH C adv F k
  map_add' := stepKH_add C adv F k
  map_smul' := stepKH_smul C adv F k

lemma runKH_add [Fintype E] (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C))
    (ψ φ : Vec n E) (k : ℕ) :
    runKH C adv F (ψ + φ) k = runKH C adv F ψ k + runKH C adv F φ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [runKH, ih, stepKH_add]

lemma runKH_smul [Fintype E] (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C))
    (c : ℂ) (ψ : Vec n E) (k : ℕ) :
    runKH C adv F (c • ψ) k = c • runKH C adv F ψ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [runKH, ih, stepKH_smul]

def gensH (C : CircuitH n) (F : Finset (LocH C)) (s0 : Vec n Unit) (k : ℕ) : Set (Vec n E) :=
  {v | ∃ σ, AllowedH C F σ ∧ ∃ φ : E → ℂ, v = Q.lift (prunH C σ s0 k) φ}

theorem runKH_mem_span [Fintype E] (C : CircuitH n) (adv : AdversaryH C E) (hadv : adv.Valid)
    (F : Finset (LocH C)) (s0 : Vec n Unit) (φ0 : E → ℂ) (k : ℕ) :
    runKH C adv F (Q.lift s0 φ0) k ∈ Submodule.span ℂ (gensH C F s0 k) := by
  induction k with
  | zero =>
    apply Submodule.subset_span
    refine ⟨fun _ => 0, ?_, φ0, rfl⟩
    intro j; refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => ?_⟩
    simp [supported]
  | succ k ih =>
    have key : gensH C F s0 k ⊆
        ((Submodule.span ℂ (gensH C F s0 (k + 1))).comap (stepLH C adv F k) : Set (Vec n E)) := by
      rintro v ⟨σ, hσ, φ, rfl⟩
      show stepKH C adv F k (Q.lift (prunH C σ s0 k) φ) ∈ Submodule.span ℂ (gensH C F s0 (k + 1))
      by_cases h : k < C.locs.length
      · by_cases hF : (⟨k, h⟩ : LocH C) ∈ F
        · simp only [stepKH, h, dif_pos, hF, if_true]
          rw [OpH.act_lift, localOp_lift]
          refine Submodule.sum_mem _ fun d hd => Submodule.sum_mem _ fun b hb => ?_
          apply Submodule.subset_span
          refine ⟨Function.update σ k (d, b), ?_, expCoef (adv F ⟨k, h⟩) φ d b, ?_⟩
          · intro j
            by_cases hj : j = k
            · subst hj
              refine ⟨fun _ hn => absurd hF hn, fun hl => absurd h (by omega), fun _ => ?_⟩
              simp only [Function.update_self]
              rw [(hadv F ⟨j, h⟩).1] at hd hb
              exact ⟨hd, hb⟩
            · simp only [Function.update_of_ne hj]; exact hσ j
          · congr 1
            simp only [prunH, h, dif_pos, Function.update_self]
            congr 1
            rw [prunH_congr C (Function.update σ k (d, b)) σ s0 k
              (fun j hj => Function.update_of_ne (by omega) _ _)]
        · simp only [stepKH, h, dif_pos, hF, if_false]
          rw [OpH.act_lift]
          apply Submodule.subset_span
          refine ⟨σ, hσ, φ, ?_⟩
          congr 1
          simp only [prunH, h, dif_pos]
          rw [(hσ k).1 h hF]
          exact (pop_zero _).symm
      · simp only [stepKH, h, dif_neg, not_false_eq_true]
        apply Submodule.subset_span
        refine ⟨σ, hσ, φ, ?_⟩
        rw [prunH, dif_neg h]
    have := Submodule.span_le.mpr key ih
    simpa [runKH, stepLH] using this

theorem nsq_runKH [Fintype E] (C : CircuitH n) (hC : CXOkH C) (adv : AdversaryH C E)
    (hadv : adv.Valid) (F : Finset (LocH C)) (ψ0 : Vec n E) (k : ℕ) :
    nsq (runKH C adv F ψ0 k) = nsq ψ0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runKH, ← ih]
    simp only [stepKH]
    have hop : ∀ (h : k < C.locs.length), ∀ c t, C.locs.get ⟨k, h⟩ = .cx c t → c ≠ t :=
      fun h c t hct => hC _ (List.get_mem _ _) c t hct
    split_ifs with h hF
    · rw [(hadv F ⟨k, h⟩).2, OpH.nsq_act _ (hop h)]
    · rw [OpH.nsq_act _ (hop h)]
    · rfl

/-! ## Frames, `prepT` commutation, and `shiftH` -/

def frameH (C : CircuitH n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) : ℕ → Pat n × Pat n
  | 0 => f0
  | k + 1 =>
    if h : k < C.locs.length then σ k + (C.locs.get ⟨k, h⟩).fwd (frameH C σ f0 k)
    else frameH C σ f0 k

def phaseH (C : CircuitH n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) : ℕ → ZMod 4
  | 0 => 0
  | k + 1 =>
    if h : k < C.locs.length then
      phaseH C σ f0 k + (C.locs.get ⟨k, h⟩).sg4 (frameH C σ f0 k).1 (frameH C σ f0 k).2 +
        z2To4 (dot (σ k).2 ((C.locs.get ⟨k, h⟩).fwd (frameH C σ f0 k)).1)
    else phaseH C σ f0 k

lemma pop_pop_z4 (a b a' b' : Pat n) (ψ : Vec n E) :
    pop a b (pop a' b' ψ) = iPow (z2To4 (dot b a')) • pop (a + a') (b + b') ψ := by
  rw [iPow_z2To4]
  exact pop_pop a b a' b' ψ

/-- Frame preservation invariant: if every location before `k` avoids qubit `q` (as `Valid` guarantees
for any `.prepT q` location) and `f0` has zero support on `q`, then `frameH C σ f0 k` also has zero
support on `q`. -/
def PrepTGuard (C : CircuitH n) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) : Prop :=
  ∀ k (h : k < C.locs.length), (C.locs.get ⟨k, h⟩).OK (frameH C σ f0 k).1 (frameH C σ f0 k).2

lemma opH_fwd_vanish_of_not_mem (op : OpH n) (q : Fin n) (hq : q ∉ op.qubits) (a b : Pat n)
    (ha : a q = 0) (hb : b q = 0) :
    (op.fwd (a, b)).1 q = 0 ∧ (op.fwd (a, b)).2 q = 0 := by
  cases op with
  | cx c t =>
    have hqc : q ≠ c := fun h => hq (by simp [OpH.qubits, h])
    have hqt : q ≠ t := fun h => hq (by simp [OpH.qubits, h])
    simp [OpH.fwd, OpH.fx, OpH.fz, ha, hb, single_ne hqt.symm, single_ne hqc.symm]
  | prepX r | hGate r | measX r =>
    have hqr : q ≠ r := fun h => hq (by simp [OpH.qubits, h])
    simp [OpH.fwd, OpH.fx, OpH.fz, Function.update_of_ne hqr, ha, hb]
  | sGate r | sdgGate r =>
    have hqr : q ≠ r := fun h => hq (by simp [OpH.qubits, h])
    simp [OpH.fwd, OpH.fx, OpH.fz, single_ne hqr.symm, ha, hb]
  | _ => simp [OpH.fwd, OpH.fx, OpH.fz, ha, hb]

lemma prepT_unocc_before_of_guard (C : CircuitH n)
    (hunocc : ∀ k (h : k < C.locs.length) q, C.locs.get ⟨k, h⟩ = .prepT q →
      ∀ j < k, ∀ hj : j < C.locs.length, q ∉ (C.locs.get ⟨j, hj⟩).qubits)
    {F : Finset (LocH C)} {σ : ℕ → Pat n × Pat n} (hσ : AllowedH C F σ)
    {f0 : Pat n × Pat n}
    (hf0 : ∀ k (h : k < C.locs.length) q, C.locs.get ⟨k, h⟩ = .prepT q → f0.1 q = 0 ∧ f0.2 q = 0) :
    PrepTGuard C σ f0 := by
  intro k hk q hprepT
  have hvan : ∀ m ≤ k, (frameH C σ f0 m).1 q = 0 ∧ (frameH C σ f0 m).2 q = 0 := by
    intro m hm
    induction m with
    | zero => exact hf0 k hk q hprepT
    | succ m ih =>
      have hm_le : m ≤ k := by omega
      obtain ⟨iha, ihb⟩ := ih hm_le
      have hmlt : m < C.locs.length := by omega
      have hnq : q ∉ (C.locs.get ⟨m, hmlt⟩).qubits := hunocc k hk q hprepT m (by omega) hmlt
      obtain ⟨fa, fb⟩ := opH_fwd_vanish_of_not_mem _ q hnq _ _ iha ihb
      obtain ⟨_, _, hsupp⟩ := hσ m
      obtain ⟨hs1, hs2⟩ := hsupp hmlt
      have hσa : (σ m).1 q = 0 := by
        simp only [supported, mem_filter, mem_univ, true_and] at hs1
        exact hs1 q (by simpa using hnq)
      have hσb : (σ m).2 q = 0 := by
        simp only [supported, mem_filter, mem_univ, true_and] at hs2
        exact hs2 q (by simpa using hnq)
      simp only [frameH, hmlt, dif_pos, Prod.fst_add, Prod.snd_add, Pi.add_apply, hσa, hσb,
        fa, fb, add_zero]
      trivial
  exact hvan k le_rfl

/-- Decidable check that every `prepT q` in `C.locs` is preceded only by operations not touching `q`.
Always true for valid circuits and trivial to check by `decide +kernel`. -/
def prepTOrderOK (ops : List (OpH n)) : Bool :=
  (List.finRange ops.length).all fun k =>
    match ops[k.val] with
    | .prepT q => (List.finRange ops.length).all fun j =>
        !(j.val < k.val) || decide (q ∉ ops[j.val].qubits)
    | _ => true

lemma prepTOrderOK_sound (C : CircuitH n) (h : prepTOrderOK C.locs = true) :
    ∀ k (hk : k < C.locs.length) q, C.locs.get ⟨k, hk⟩ = .prepT q →
      ∀ j < k, ∀ hj : j < C.locs.length, q ∉ (C.locs.get ⟨j, hj⟩).qubits := by
  intro k hk q hprep j hjk hj
  unfold prepTOrderOK at h
  rw [List.all_eq_true] at h
  have h1 := h ⟨k, hk⟩ (List.mem_finRange _)
  have hprep' : C.locs[(⟨k, hk⟩ : Fin _).val] = OpH.prepT q := hprep
  rw [hprep'] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 ⟨j, hj⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq] at h2
  rcases h2 with hle | hnot
  · omega
  · exact hnot

/-- **The extended shift theorem (`ZMod 4` phases and fresh `prepT`).** -/
theorem shiftH (C : CircuitH n) (hC : CXOkH C) (σ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n)
    (hg : PrepTGuard C σ f0) (ψ0 : Vec n E) (k : ℕ) :
    prunH C σ (pop f0.1 f0.2 ψ0) k =
      iPow (phaseH C σ f0 k) • pop (frameH C σ f0 k).1 (frameH C σ f0 k).2 (irunH C ψ0 k) := by
  induction k with
  | zero => simp [prunH, irunH, phaseH, frameH]
  | succ k ih =>
    by_cases h : k < C.locs.length
    · have e1 : prunH C σ (pop f0.1 f0.2 ψ0) (k + 1) =
          pop (σ k).1 (σ k).2 ((C.locs.get ⟨k, h⟩).act (prunH C σ (pop f0.1 f0.2 ψ0) k)) := by
        simp [prunH, h]
      have e2 : irunH C ψ0 (k + 1) = (C.locs.get ⟨k, h⟩).act (irunH C ψ0 k) := by
        rw [irunH_succ]; simp [h]
      have hop : ∀ c t, C.locs.get ⟨k, h⟩ = .cx c t → c ≠ t :=
        fun c t hct => hC _ (List.get_mem _ _) c t hct
      rw [e1, e2, ih, OpH.act_smul, (C.locs.get ⟨k, h⟩).act_pop hop (hg k h), pop_smul,
        pop_smul, pop_pop_z4, smul_smul, smul_smul]
      simp only [frameH, phaseH, h, dif_pos, OpH.fwd, Prod.fst_add, Prod.snd_add]
      congr 1
      rw [iPow_add, iPow_add]
    · have e1 : prunH C σ (pop f0.1 f0.2 ψ0) (k + 1) = prunH C σ (pop f0.1 f0.2 ψ0) k := by
        simp [prunH, h]
      have e2 : irunH C ψ0 (k + 1) = irunH C ψ0 k := by
        rw [irunH_succ]; simp [h]
      rw [e1, e2, ih]
      simp [frameH, phaseH, h]

theorem support_shiftH (C : CircuitH n) (hC : CXOkH C) (σ : ℕ → Pat n × Pat n)
    (hg : PrepTGuard C σ 0) (ψ0 : Vec n E) (k : ℕ) (r : Pat n) (e : E)
    (hne : prunH C σ ψ0 k r e ≠ 0) :
    irunH C ψ0 k (r + (frameH C σ 0 k).1) e ≠ 0 := by
  have hsh := shiftH C hC σ 0 hg ψ0 k
  rw [show pop (0 : Pat n × Pat n).1 (0 : Pat n × Pat n).2 ψ0 = ψ0 from pop_zero ψ0] at hsh
  rw [hsh] at hne
  simp only [pop, Pi.smul_apply, smul_eq_mul] at hne
  intro h0; exact hne (by rw [h0]; ring)

theorem detectorH (C : CircuitH n) (hC : CXOkH C) (b0 w : Pat n)
    (hg : PrepTGuard C (fun _ => 0) (0, b0))
    (hfr : frameH C (fun _ => 0) (0, b0) C.locs.length = (0, w))
    (hph : phaseH C (fun _ => 0) (0, b0) C.locs.length = 0)
    (e0 : E → ℂ) (r : Pat n) (e : E) (hne : irunH C (init e0) C.locs.length r e ≠ 0) :
    dot w r = 0 := by
  have h := shiftH C hC (fun _ => 0) (0, b0) hg (init e0 : Vec n E) C.locs.length
  rw [show pop (0, b0).1 (0, b0).2 (init e0 : Vec n E) = init e0 from pop_zero_init b0 e0,
    hfr, hph] at h
  have h2 := congrFun (congrFun h r) e
  change irunH C (init e0) C.locs.length r e = _ at h2
  simp only [pop, Pi.smul_apply, smul_eq_mul, iPow_zero, one_mul, add_zero] at h2
  have : sgn (dot w r) = 1 := by
    have h3 : (sgn (dot w r) - 1) * irunH C (init e0) C.locs.length r e = 0 := by
      rw [sub_mul, ← h2]; ring
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 hne
  exact (sgn_eq_one_iff _).mp this

lemma frameH_add (C : CircuitH n) (σ τ : ℕ → Pat n × Pat n) (f g : Pat n × Pat n) (k : ℕ) :
    frameH C (σ + τ) (f + g) k = frameH C σ f k + frameH C τ g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frameH]
    split_ifs
    · rw [ih, OpH.fwd_add, Pi.add_apply]; abel
    · exact ih

def propFromH (C : CircuitH n) (k : ℕ) (v : Pat n × Pat n) : Pat n × Pat n :=
  frameH C (fun j => if j = k then v else 0) 0 C.locs.length

/-! ## Computable bitmask checks (`CheckH` + `Fin 4` phases) -/

def OpH.fxN : OpH n → ℕ → ℕ → ℕ
  | .cx c t, a, _ => if a.testBit c.val then a ^^^ 2 ^ t.val else a
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b => setB a q.val (b.testBit q.val)
  | _, a, _ => a

def OpH.fzN : OpH n → ℕ → ℕ → ℕ
  | .cx c t, _, b => if b.testBit t.val then b ^^^ 2 ^ c.val else b
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b => setB b q.val (a.testBit q.val)
  | .sGate q, a, b | .sdgGate q, a, b => if a.testBit q.val then b ^^^ 2 ^ q.val else b
  | _, _, b => b

def OpH.sg4N : OpH n → ℕ → ℕ → Fin 4
  | .prepX q, a, b | .hGate q, a, b | .measX q, a, b =>
    if a.testBit q.val && b.testBit q.val then 2 else 0
  | .sGate q, a, _ => if a.testBit q.val then 1 else 0
  | .sdgGate q, a, _ => if a.testBit q.val then 3 else 0
  | .xGate q, _, b => if b.testBit q.val then 2 else 0
  | .zGate q, a, _ => if a.testBit q.val then 2 else 0
  | _, _, _ => 0

def toZ4 (c : Fin 4) : ZMod 4 := c

lemma toZ4_add (a b : Fin 4) : toZ4 (a + b) = toZ4 a + toZ4 b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma toPat_fxNH (op : OpH n) (a b : ℕ) :
    toPat n (op.fxN a b) = op.fx (toPat n a) (toPat n b) := by
  cases op with
  | cx c t =>
    simp only [OpH.fxN, OpH.fx, toPat_bit]
    split_ifs with h
    · rw [toPat_xor, toPat_pow, one_smul]
    · rw [zero_smul, add_zero]
  | prepX q | hGate q | measX q => simp only [OpH.fxN, OpH.fx]; rw [toPat_setB]; rfl
  | _ => rfl

lemma toPat_fzNH (op : OpH n) (a b : ℕ) :
    toPat n (op.fzN a b) = op.fz (toPat n a) (toPat n b) := by
  cases op with
  | cx c t =>
    simp only [OpH.fzN, OpH.fz, toPat_bit]
    split_ifs with h
    · rw [toPat_xor, toPat_pow, one_smul]
    · rw [zero_smul, add_zero]
  | prepX q | hGate q | measX q => simp only [OpH.fzN, OpH.fz]; rw [toPat_setB]; rfl
  | sGate q | sdgGate q =>
    simp only [OpH.fzN, OpH.fz, toPat_bit]
    split_ifs with h
    · rw [toPat_xor, toPat_pow, one_smul]
    · rw [zero_smul, add_zero]
  | _ => rfl

lemma sg4N_eq (op : OpH n) (a b : ℕ) :
    toZ4 (op.sg4N a b) = op.sg4 (toPat n a) (toPat n b) := by
  cases op with
  | prepX q | hGate q | measX q =>
    simp only [OpH.sg4N, OpH.sg4, toPat_bit, toZ4, z2To4]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (b.testBit q.val) with h2 | h2 <;>
    simp [h1, h2] <;> rfl
  | sGate q =>
    simp only [OpH.sg4N, OpH.sg4, toPat_bit, toZ4]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h1 | h1 <;> simp [h1] <;> rfl
  | sdgGate q =>
    simp only [OpH.sg4N, OpH.sg4, toPat_bit, toZ4]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h1 | h1 <;> simp [h1] <;> rfl
  | xGate q =>
    simp only [OpH.sg4N, OpH.sg4, toPat_bit, toZ4, z2To4]
    rcases Bool.eq_false_or_eq_true (b.testBit q.val) with h2 | h2 <;> simp [h2] <;> rfl
  | zGate q =>
    simp only [OpH.sg4N, OpH.sg4, toPat_bit, toZ4, z2To4]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h1 | h1 <;> simp [h1] <;> rfl
  | _ => rfl

def stepNH (st : ℕ × ℕ × Fin 4) (op : OpH n) : ℕ × ℕ × Fin 4 :=
  (op.fxN st.1 st.2.1, op.fzN st.1 st.2.1, st.2.2 + op.sg4N st.1 st.2.1)

def iterNH (ops : List (OpH n)) (st : ℕ × ℕ × Fin 4) : ℕ × ℕ × Fin 4 :=
  ops.foldl stepNH st

def toPPH (st : ℕ × ℕ × Fin 4) : Pat n × Pat n := (toPat n st.1, toPat n st.2.1)

lemma fwdH_toPPH (op : OpH n) (st : ℕ × ℕ × Fin 4) :
    op.fwd (toPPH st) = toPPH (stepNH st op) := by
  simp [OpH.fwd, toPPH, stepNH, toPat_fxNH, toPat_fzNH]

lemma frameH_zero_eq (C : CircuitH n) (a0 b0 : ℕ) (k : ℕ) (hk : k ≤ C.locs.length) :
    frameH C (fun _ => 0) (toPat n a0, toPat n b0) k =
        toPPH (iterNH (C.locs.take k) (a0, b0, 0)) ∧
      phaseH C (fun _ => 0) (toPat n a0, toPat n b0) k =
        toZ4 (iterNH (C.locs.take k) (a0, b0, 0)).2.2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hlt : k < C.locs.length := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have htake : C.locs.take (k + 1) = C.locs.take k ++ [C.locs.get ⟨k, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    simp only [frameH, phaseH, hlt, dif_pos, ih1, ih2, htake, iterNH, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · simp only [zero_add]; exact fwdH_toPPH _ _
    · simp only [Prod.snd_zero, dot_zero_left, z2To4_zero, add_zero,
        stepNH, toZ4_add]
      rw [sg4N_eq]; rfl

lemma frameH_single_before (C : CircuitH n) (k : ℕ) (v : Pat n × Pat n) (j : ℕ) (hj : j ≤ k) :
    frameH C (fun i => if i = k then v else 0) 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [frameH]
    split_ifs with h h2
    · omega
    · rw [ih (by omega), OpH.fwd_zero, add_zero]
    · exact ih (by omega)

def propPatH (ops : List (OpH n)) (v : Pat n × Pat n) : Pat n × Pat n :=
  ops.foldl (fun v op => op.fwd v) v

lemma propPatH_add (ops : List (OpH n)) (v v' : Pat n × Pat n) :
    propPatH ops (v + v') = propPatH ops v + propPatH ops v' := by
  induction ops generalizing v v' with
  | nil => rfl
  | cons op ops ih => simp only [propPatH, List.foldl_cons] at ih ⊢; rw [OpH.fwd_add, ih]

lemma frameH_single_after (C : CircuitH n) (k : ℕ) (hk : k < C.locs.length) (v : Pat n × Pat n)
    (j : ℕ) (hj : k + 1 + j ≤ C.locs.length) :
    frameH C (fun i => if i = k then v else 0) 0 (k + 1 + j) =
      propPatH ((C.locs.drop (k + 1)).take j) v := by
  induction j with
  | zero =>
    simp only [frameH, hk, dif_pos, if_true]
    rw [frameH_single_before C k _ k le_rfl, OpH.fwd_zero, add_zero]
    simp [propPatH]
  | succ j ih =>
    have hlt : k + 1 + j < C.locs.length := by omega
    rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
    simp only [frameH, hlt, dif_pos]
    rw [if_neg (by omega), zero_add, ih (by omega)]
    have hd : j < (C.locs.drop (k + 1)).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hd]
    simp only [propPatH, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    simp [List.getElem_drop]

lemma propFromH_eq_pat (C : CircuitH n) (k : ℕ) (hk : k < C.locs.length) (v : Pat n × Pat n) :
    propFromH C k v = propPatH (C.locs.drop (k + 1)) v := by
  have := frameH_single_after C k hk v (C.locs.length - (k + 1)) (by omega)
  rw [show k + 1 + (C.locs.length - (k + 1)) = C.locs.length by omega] at this
  unfold propFromH
  rw [this, List.take_of_length_le (by simp)]

/-- Computable detector verifier for extended `OpH` circuits (`certs` only supported on non-`prepT` qubits). -/
def detsOKH (L : List (OpH n)) (rows certs : List ℕ) : Bool :=
  prepTOrderOK L &&
  rows.length == certs.length &&
  (rows.zip certs).all fun wb =>
    (L.all fun op => match op with | .prepT q => !(wb.2.testBit q.val) | _ => true) &&
    let st := iterNH L (0, wb.2, 0)
    st.1 == 0 && st.2.1 == wb.1 && st.2.2 == 0

lemma detsOKH_sound (C : CircuitH n) (hC : CXOkH C) (rows certs : List ℕ)
    (h : detsOKH C.locs rows certs = true) (w : ℕ) (hw : w ∈ rows) (r : Pat n)
    (hr : irunH C (init0 : Vec n Unit) C.locs.length r () ≠ 0) : dot (toPat n w) r = 0 := by
  unfold detsOKH at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hord, hlen⟩, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < certs.length := hlen ▸ hi
  have hz : (rows[i], certs[i]) ∈ rows.zip certs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi'], by simp⟩
  have hrec := hall _ hz
  have hnt := hrec.1
  have h1 := hrec.2.1.1
  have h2 := hrec.2.1.2
  have h3 := hrec.2.2
  have hguard : PrepTGuard C (fun _ => 0) (0, toPat n certs[i]) := by
    apply prepT_unocc_before_of_guard C (prepTOrderOK_sound C hord) (F := ∅)
      (by intro k; refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => ⟨by simp [supported], by simp [supported]⟩⟩)
    intro k hk q hprepT
    refine ⟨rfl, ?_⟩
    have hbit := hnt (C.locs.get ⟨k, hk⟩) (List.get_mem _ _)
    rw [hprepT] at hbit
    simp only [Bool.not_eq_true'] at hbit
    simp [toPat, hbit]
  obtain ⟨f1, f2⟩ := frameH_zero_eq C 0 certs[i] C.locs.length le_rfl
  rw [List.take_of_length_le le_rfl, toPat_zero] at f1 f2
  apply detectorH C hC (toPat n certs[i]) (toPat n rows[i]) hguard
  · rw [f1]; simp [toPPH, h1, h2]
  · rw [f2, h3]; rfl
  · exact hr

def cxOKH {n : ℕ} (L : List (OpH n)) : Bool :=
  L.all fun op => match op with | .cx c t => c != t | _ => true

lemma cxOKH_sound (C : CircuitH n) (h : cxOKH C.locs = true) : CXOkH C := by
  intro op hop c t hct
  unfold cxOKH at h
  rw [List.all_eq_true] at h
  have := h op hop
  subst hct
  simpa using this

lemma frameH_zero_zero (C : CircuitH n) (k : ℕ) : frameH C (fun _ => 0) 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [frameH]; split_ifs <;> simp [ih]

end HR
end FTQC
