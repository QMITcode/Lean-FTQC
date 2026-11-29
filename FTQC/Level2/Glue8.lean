/-
# Level 2: the gadget facts of every location type, and the local cases

* `typeOK`: every location type passes the kernel gadget checks (template length, silent and
  zeroing checks, codeword inputs, residuals on each input block, single faults at every tick).
* `loc_core`: in the local frame of a location, with start mask a codeword plus a residual, the
  main part of the decoded insertion is zero in the two cases of the gadget lemma: one fault and no
  residual, or no fault and a residual of weight at most one on one input block.
-/
import FTQC.Level2.LocsMem
import FTQC.Level2.GadgetCheck
import FTQC.Level2.GadgetCheck2
import FTQC.Level2.GadgetSingle_pz
import FTQC.Level2.GadgetSingle_px
import FTQC.Level2.GadgetSingle_cx0
import FTQC.Level2.GadgetSingle_cx1
import FTQC.Level2.GadgetSingle_cx2
import FTQC.Level2.GadgetSingle_cx3
import FTQC.Level2.GadgetSingle_id
import FTQC.Level2.GadgetSingle_mz
import FTQC.Level2.GadgetSingle_mx

namespace FTQC

namespace Q

namespace L2

/-- the gadget facts of a location type -/
structure TypeOK (L : LType) : Prop where
  len : L.tpl.length = 16
  silent : silentOK L = true
  codes : inCodesOK L = true
  zero : zeroOK L = true
  resid : ∀ o ∈ L.inb, residOK_o L o = true
  single : ∀ t < 16, singleOK2_t L t = true

variable {n1 : ℕ}

theorem typeOK (o : Op n1) : TypeOK (ltypeOf o) := by
  cases o
  · refine ⟨rfl, LT_pz_silent, LT_pz_inCodes, LT_pz_zero, fun o h => by simp [LT_pz] at h, ?_⟩
    intro t ht; interval_cases t
    all_goals first
      | exact LT_pz_single2_0 | exact LT_pz_single2_1 | exact LT_pz_single2_2
      | exact LT_pz_single2_3 | exact LT_pz_single2_4 | exact LT_pz_single2_5
      | exact LT_pz_single2_6 | exact LT_pz_single2_7 | exact LT_pz_single2_8
      | exact LT_pz_single2_9 | exact LT_pz_single2_10 | exact LT_pz_single2_11
      | exact LT_pz_single2_12 | exact LT_pz_single2_13 | exact LT_pz_single2_14
      | exact LT_pz_single2_15
  · refine ⟨rfl, LT_px_silent, LT_px_inCodes, LT_px_zero, fun o h => by simp [LT_px] at h, ?_⟩
    intro t ht; interval_cases t
    all_goals first
      | exact LT_px_single2_0 | exact LT_px_single2_1 | exact LT_px_single2_2
      | exact LT_px_single2_3 | exact LT_px_single2_4 | exact LT_px_single2_5
      | exact LT_px_single2_6 | exact LT_px_single2_7 | exact LT_px_single2_8
      | exact LT_px_single2_9 | exact LT_px_single2_10 | exact LT_px_single2_11
      | exact LT_px_single2_12 | exact LT_px_single2_13 | exact LT_px_single2_14
      | exact LT_px_single2_15
  · refine ⟨rfl, LT_cx_silent, LT_cx_inCodes, LT_cx_zero, fun o h => ?_, ?_⟩
    · simp only [LT_cx, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact LT_cx_resid_0
      · exact LT_cx_resid_7
    intro t ht; interval_cases t
    all_goals first
      | exact LT_cx_single2_0 | exact LT_cx_single2_1 | exact LT_cx_single2_2
      | exact LT_cx_single2_3 | exact LT_cx_single2_4 | exact LT_cx_single2_5
      | exact LT_cx_single2_6 | exact LT_cx_single2_7 | exact LT_cx_single2_8
      | exact LT_cx_single2_9 | exact LT_cx_single2_10 | exact LT_cx_single2_11
      | exact LT_cx_single2_12 | exact LT_cx_single2_13 | exact LT_cx_single2_14
      | exact LT_cx_single2_15
  · refine ⟨rfl, LT_id_silent, LT_id_inCodes, LT_id_zero, fun o h => ?_, ?_⟩
    · simp only [LT_id, List.mem_singleton] at h; subst h; exact LT_id_resid_0
    intro t ht; interval_cases t
    all_goals first
      | exact LT_id_single2_0 | exact LT_id_single2_1 | exact LT_id_single2_2
      | exact LT_id_single2_3 | exact LT_id_single2_4 | exact LT_id_single2_5
      | exact LT_id_single2_6 | exact LT_id_single2_7 | exact LT_id_single2_8
      | exact LT_id_single2_9 | exact LT_id_single2_10 | exact LT_id_single2_11
      | exact LT_id_single2_12 | exact LT_id_single2_13 | exact LT_id_single2_14
      | exact LT_id_single2_15
  · refine ⟨rfl, LT_mz_silent, LT_mz_inCodes, LT_mz_zero, fun o h => ?_, ?_⟩
    · simp only [LT_mz, List.mem_singleton] at h; subst h; exact LT_mz_resid_0
    intro t ht; interval_cases t
    all_goals first
      | exact LT_mz_single2_0 | exact LT_mz_single2_1 | exact LT_mz_single2_2
      | exact LT_mz_single2_3 | exact LT_mz_single2_4 | exact LT_mz_single2_5
      | exact LT_mz_single2_6 | exact LT_mz_single2_7 | exact LT_mz_single2_8
      | exact LT_mz_single2_9 | exact LT_mz_single2_10 | exact LT_mz_single2_11
      | exact LT_mz_single2_12 | exact LT_mz_single2_13 | exact LT_mz_single2_14
      | exact LT_mz_single2_15
  · refine ⟨rfl, LT_mx_silent, LT_mx_inCodes, LT_mx_zero, fun o h => ?_, ?_⟩
    · simp only [LT_mx, List.mem_singleton] at h; subst h; exact LT_mx_resid_0
    intro t ht; interval_cases t
    all_goals first
      | exact LT_mx_single2_0 | exact LT_mx_single2_1 | exact LT_mx_single2_2
      | exact LT_mx_single2_3 | exact LT_mx_single2_4 | exact LT_mx_single2_5
      | exact LT_mx_single2_6 | exact LT_mx_single2_7 | exact LT_mx_single2_8
      | exact LT_mx_single2_9 | exact LT_mx_single2_10 | exact LT_mx_single2_11
      | exact LT_mx_single2_12 | exact LT_mx_single2_13 | exact LT_mx_single2_14
      | exact LT_mx_single2_15

/-- a residual of weight at most one in each sector on the input block at offset `o` -/
def ResOne (L : LType) (r : ℕ × ℕ) : Prop :=
  ∃ o ∈ L.inb, ∃ a < 8, ∃ b < 8,
    r = (if a = 0 then 0 else 2 ^ (o + a - 1), if b = 0 then 0 else 2 ^ (o + b - 1))

/-- **One fault, codeword input.** -/
theorem loc_single (L : LType) (hT : TypeOK L) (c : ℕ × ℕ) (hc : CodeIn L c) (t : ℕ) (ht : t < 16)
    (qs : List ℕ) (hqs : qs ∈ locsAt L t) (p : ℕ × ℕ) (hp : p ∈ paulisOn2 qs) :
    mainM L (mdelta L c fun j => if j = t then p else (0, 0)) = (0, 0) :=
  gadget_single2 L hT.len hT.silent hT.codes hT.zero t (by omega) (hT.single t ht) c hc qs hqs p hp

lemma mdelta_zero (L : LType) (hz : zeroOK L = true) :
    mdelta L (0, 0) (fun _ => (0, 0)) = (0, 0) := by
  unfold mdelta
  simp only
  rw [mK_zero_before L hz _ 16 (fun _ _ => rfl), mdec_zero]
  have hpa : (if L.inb = [] then ((0 : ℕ), (0 : ℕ)) else mdec L.blk (0, 0)) = (0, 0) := by
    split_ifs <;> simp [mdec_zero]
  rw [hpa, mprop_zero]
  rfl

lemma mainM_zero (L : LType) : mainM L (0, 0) = (0, 0) := by
  unfold mainM; split_ifs <;> rfl

/-- **No fault, codeword input plus a residual on one block.** -/
theorem loc_none (L : LType) (hT : TypeOK L) (c : ℕ × ℕ) (hc : CodeIn L c) (r : ℕ × ℕ)
    (hr : r = (0, 0) ∨ ResOne L r) :
    mainM L (mdelta L (pxor c r) fun _ => (0, 0)) = (0, 0) := by
  rcases hr with rfl | ⟨o, ho, a, ha, b, hb, rfl⟩
  · rw [mdelta_code L hT.len hT.silent hT.codes c hc, mdelta_zero L hT.zero, mainM_zero]
  · rw [gadget_resid L hT.len hT.silent hT.codes o (hT.resid o ho) c hc a b ha hb, mainM_zero]

end L2

end Q

end FTQC
