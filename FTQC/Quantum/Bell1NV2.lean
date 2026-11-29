/-
# Level one: a second two-fault witness, on the X_L X_L output bit

`nv_twoFaultsXX`: two X faults after the Hadamards of the X-basis readout of block A (qubits 0
and 1, locations 798 and 800) flip the decoded X_L X_L; the failure probability is positive
under the independent law. `zz_value`, `xx_value`: the decoder returns `1` (Z_L Z_L flipped) for
the witness of `Bell1NV` and `2` (X_L X_L flipped) for this one; so each output bit is live.
-/
import FTQC.Quantum.Bell1NV

namespace FTQC

namespace Q

namespace Bell1

def ℓc : Loc circ := ⟨798, by have := len_gt; omega⟩
def ℓd : Loc circ := ⟨800, by have := len_gt; omega⟩

/-- the two faulty locations -/
def F1 : Finset (Loc circ) := {ℓc, ℓd}

/-- X on qubit 22 at location 798, X on qubit 23 at location 800 -/
def τx : Loc circ → Pat 77 × Pat 77 := fun ℓ =>
  if ℓ = ℓc then (Q.single (fq 0), 0) else if ℓ = ℓd then (Q.single (fq 1), 0) else 0

lemma get_c : circ.locs.get ℓc = Op.measX (fq 0) := by
  have h798 : locsLit[798]? = some (Op.measX (fq 0)) := by decide +kernel
  have : ∀ (L : List (Op 77)) (h : 798 < L.length), L = locsLit →
      L.get ⟨798, h⟩ = Op.measX (fq 0) := by
    intro L h e; subst e
    rw [List.getElem?_eq_getElem h] at h798
    simpa using h798
  exact this _ _ locs_eq

lemma get_d : circ.locs.get ℓd = Op.measX (fq 1) := by
  have h800 : locsLit[800]? = some (Op.measX (fq 1)) := by decide +kernel
  have : ∀ (L : List (Op 77)) (h : 800 < L.length), L = locsLit →
      L.get ⟨800, h⟩ = Op.measX (fq 1) := by
    intro L h e; subst e
    rw [List.getElem?_eq_getElem h] at h800
    simpa using h800
  exact this _ _ locs_eq

lemma ℓd_ne : ℓd ≠ ℓc := by simp [ℓc, ℓd]

lemma hτxx : ∀ ℓ, (τx ℓ).1 ∈ supported (circ.locs.get ℓ).qubits.toFinset ∧
    (τx ℓ).2 ∈ supported (circ.locs.get ℓ).qubits.toFinset := by
  intro ℓ
  by_cases ha : ℓ = ℓc
  · subst ha
    have : τx ℓc = (Q.single (fq 0), 0) := by unfold τx; exact if_pos rfl
    rw [this, get_c]
    exact pair_supp (List.mem_toFinset.mpr (List.mem_singleton_self _))
  · by_cases hb : ℓ = ℓd
    · subst hb
      have : τx ℓd = (Q.single (fq 1), 0) := by unfold τx; rw [if_neg ℓd_ne]; exact if_pos rfl
      rw [this, get_d]
      exact pair_supp (List.mem_toFinset.mpr (List.mem_singleton_self _))
    · have : τx ℓ = 0 := by unfold τx; rw [if_neg ha, if_neg hb]
      rw [this]
      exact zero_supp _

lemma ins_eqx : insOf circ F1 τx = (fun j => if j = 798 then (toPat 77 (2 ^ (fq 0).val), toPat 77 0) else 0) +
    (fun j => if j = 800 then (toPat 77 (2 ^ (fq 1).val), toPat 77 0) else 0) := by
  funext j
  have e22 : toPat 77 (2 ^ (fq 0).val) = Q.single (fq 0) := toPat_pow (fq 0)
  have e23 : toPat 77 (2 ^ (fq 1).val) = Q.single (fq 1) := toPat_pow (fq 1)
  simp only [insOf, Pi.add_apply, toPat_zero, e22, e23]
  by_cases hj : j < circ.locs.length
  · rw [dif_pos hj]
    by_cases h1 : j = 798
    · subst h1
      have : (⟨798, hj⟩ : Loc circ) = ℓc := rfl
      simp [this, F1, τx]
    · by_cases h2 : j = 800
      · subst h2
        have : (⟨800, hj⟩ : Loc circ) = ℓd := rfl
        simp [this, F1, τx, ℓd_ne]
      · have hn : (⟨j, hj⟩ : Loc circ) ∉ F1 := by
          simp only [F1, Finset.mem_insert, Finset.mem_singleton, ℓc, ℓd, Fin.mk.injEq]
          omega
        simp [hn, h1, h2]
  · rw [dif_neg hj]
    have h1 : j ≠ 798 := by have := len_gt; omega
    have h2 : j ≠ 800 := by have := len_gt; omega
    simp [h1, h2]

theorem nv_twoFaultsXX (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (pauliAdv circ Unit F1 τx).Valid ∧ NoiseLS circ (bern p) p ∧
    0 < failProb circ (bern p) (pauliAdv circ Unit F1 τx) (fun _ _ => 1) D 0 := by
  refine ⟨pauliAdv_valid circ Unit F1 τx hτxx, (nv_law p hp0.le hp1.le).2, ?_⟩
  apply failProb_pos circ cxok rows certs (runDec steps outs) 0 dets F1 τx hτxx _ p hp0 hp1
  have hf := frame_add circ (fun j => if j = 798 then (toPat 77 (2 ^ (fq 0).val), toPat 77 0) else 0)
    (fun j => if j = 800 then (toPat 77 (2 ^ (fq 1).val), toPat 77 0) else 0) 0 0 circ.locs.length
  rw [show (0 : Pat 77 × Pat 77) + 0 = 0 from add_zero 0] at hf
  rw [ins_eqx, hf]
  have ha := propFrom_eq circ 798 (by have := len_gt; omega) (2 ^ (fq 0).val) 0
  have hb := propFrom_eq circ 800 (by have := len_gt; omega) (2 ^ (fq 1).val) 0
  unfold propFrom at ha hb
  rw [ha, hb]
  simp only [toPP, Prod.fst_add]
  rw [← toPat_xor, detBits_toPat, locs_eq]
  decide +kernel

theorem zz_value : runDec steps outs (detBitsN 77 rows
    ((iterN (locsLit.drop (813 + 1)) (2 ^ (fq 22).val, 0, false)).1 ^^^
      (iterN (locsLit.drop (815 + 1)) (2 ^ (fq 23).val, 0, false)).1)) = 1 := by decide +kernel

theorem xx_value : runDec steps outs (detBitsN 77 rows
    ((iterN (locsLit.drop (798 + 1)) (2 ^ (fq 0).val, 0, false)).1 ^^^
      (iterN (locsLit.drop (800 + 1)) (2 ^ (fq 1).val, 0, false)).1)) = 2 := by decide +kernel

end Bell1

end Q

end FTQC
