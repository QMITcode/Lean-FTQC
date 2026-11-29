/-
# Level 2: the gadget facts of every location type, and the local cases

* `typeOK`: every location type passes the kernel gadget checks (template length, silent and
  zeroing checks, codeword inputs, residuals on each input block, single faults at every tick).
* `loc_core`: in the local frame of a location, with start mask a codeword plus a residual, the
  main part of the decoded insertion is zero in the two cases of the gadget lemma: one fault and no
  residual, or no fault and a residual of weight at most one on one input block.
-/
import FTQC.Level2.LocsMem
import FTQC.Level2.MacroStruct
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

theorem typeOK_pz : silentOK LT_pz = true ∧ inCodesOK LT_pz = true ∧ zeroOK LT_pz = true ∧
    (∀ o ∈ LT_pz.inb, residOK_o LT_pz o = true) ∧ ∀ t < 16, singleOK2_t LT_pz t = true := by
  refine ⟨LT_pz_silent, LT_pz_inCodes, LT_pz_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp [LT_pz] at h
  · interval_cases t
    exacts [LT_pz_single2_0, LT_pz_single2_1, LT_pz_single2_2, LT_pz_single2_3, LT_pz_single2_4, LT_pz_single2_5, LT_pz_single2_6, LT_pz_single2_7, LT_pz_single2_8, LT_pz_single2_9, LT_pz_single2_10, LT_pz_single2_11, LT_pz_single2_12, LT_pz_single2_13, LT_pz_single2_14, LT_pz_single2_15]

theorem typeOK_px : silentOK LT_px = true ∧ inCodesOK LT_px = true ∧ zeroOK LT_px = true ∧
    (∀ o ∈ LT_px.inb, residOK_o LT_px o = true) ∧ ∀ t < 16, singleOK2_t LT_px t = true := by
  refine ⟨LT_px_silent, LT_px_inCodes, LT_px_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp [LT_px] at h
  · interval_cases t
    exacts [LT_px_single2_0, LT_px_single2_1, LT_px_single2_2, LT_px_single2_3, LT_px_single2_4, LT_px_single2_5, LT_px_single2_6, LT_px_single2_7, LT_px_single2_8, LT_px_single2_9, LT_px_single2_10, LT_px_single2_11, LT_px_single2_12, LT_px_single2_13, LT_px_single2_14, LT_px_single2_15]

theorem typeOK_cx : silentOK LT_cx = true ∧ inCodesOK LT_cx = true ∧ zeroOK LT_cx = true ∧
    (∀ o ∈ LT_cx.inb, residOK_o LT_cx o = true) ∧ ∀ t < 16, singleOK2_t LT_cx t = true := by
  refine ⟨LT_cx_silent, LT_cx_inCodes, LT_cx_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp only [LT_cx, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact LT_cx_resid_0
    · exact LT_cx_resid_7
  · interval_cases t
    exacts [LT_cx_single2_0, LT_cx_single2_1, LT_cx_single2_2, LT_cx_single2_3, LT_cx_single2_4, LT_cx_single2_5, LT_cx_single2_6, LT_cx_single2_7, LT_cx_single2_8, LT_cx_single2_9, LT_cx_single2_10, LT_cx_single2_11, LT_cx_single2_12, LT_cx_single2_13, LT_cx_single2_14, LT_cx_single2_15]

theorem typeOK_id : silentOK LT_id = true ∧ inCodesOK LT_id = true ∧ zeroOK LT_id = true ∧
    (∀ o ∈ LT_id.inb, residOK_o LT_id o = true) ∧ ∀ t < 16, singleOK2_t LT_id t = true := by
  refine ⟨LT_id_silent, LT_id_inCodes, LT_id_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp only [LT_id, List.mem_singleton] at h; subst h; exact LT_id_resid_0
  · interval_cases t
    exacts [LT_id_single2_0, LT_id_single2_1, LT_id_single2_2, LT_id_single2_3, LT_id_single2_4, LT_id_single2_5, LT_id_single2_6, LT_id_single2_7, LT_id_single2_8, LT_id_single2_9, LT_id_single2_10, LT_id_single2_11, LT_id_single2_12, LT_id_single2_13, LT_id_single2_14, LT_id_single2_15]

theorem typeOK_mz : silentOK LT_mz = true ∧ inCodesOK LT_mz = true ∧ zeroOK LT_mz = true ∧
    (∀ o ∈ LT_mz.inb, residOK_o LT_mz o = true) ∧ ∀ t < 16, singleOK2_t LT_mz t = true := by
  refine ⟨LT_mz_silent, LT_mz_inCodes, LT_mz_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp only [LT_mz, List.mem_singleton] at h; subst h; exact LT_mz_resid_0
  · interval_cases t
    exacts [LT_mz_single2_0, LT_mz_single2_1, LT_mz_single2_2, LT_mz_single2_3, LT_mz_single2_4, LT_mz_single2_5, LT_mz_single2_6, LT_mz_single2_7, LT_mz_single2_8, LT_mz_single2_9, LT_mz_single2_10, LT_mz_single2_11, LT_mz_single2_12, LT_mz_single2_13, LT_mz_single2_14, LT_mz_single2_15]

theorem typeOK_mx : silentOK LT_mx = true ∧ inCodesOK LT_mx = true ∧ zeroOK LT_mx = true ∧
    (∀ o ∈ LT_mx.inb, residOK_o LT_mx o = true) ∧ ∀ t < 16, singleOK2_t LT_mx t = true := by
  refine ⟨LT_mx_silent, LT_mx_inCodes, LT_mx_zero, fun o h => ?_, fun t ht => ?_⟩
  · simp only [LT_mx, List.mem_singleton] at h; subst h; exact LT_mx_resid_0
  · interval_cases t
    exacts [LT_mx_single2_0, LT_mx_single2_1, LT_mx_single2_2, LT_mx_single2_3, LT_mx_single2_4, LT_mx_single2_5, LT_mx_single2_6, LT_mx_single2_7, LT_mx_single2_8, LT_mx_single2_9, LT_mx_single2_10, LT_mx_single2_11, LT_mx_single2_12, LT_mx_single2_13, LT_mx_single2_14, LT_mx_single2_15]

theorem typeOK (o : Op n1) : TypeOK (ltypeOf o) := by
  have hl := (ok_ops o).1
  cases o
  · obtain ⟨a, b, c, d, e⟩ := typeOK_pz; exact ⟨hl, a, b, c, d, e⟩
  · obtain ⟨a, b, c, d, e⟩ := typeOK_px; exact ⟨hl, a, b, c, d, e⟩
  · obtain ⟨a, b, c, d, e⟩ := typeOK_cx; exact ⟨hl, a, b, c, d, e⟩
  · obtain ⟨a, b, c, d, e⟩ := typeOK_id; exact ⟨hl, a, b, c, d, e⟩
  · obtain ⟨a, b, c, d, e⟩ := typeOK_mz; exact ⟨hl, a, b, c, d, e⟩
  · obtain ⟨a, b, c, d, e⟩ := typeOK_mx; exact ⟨hl, a, b, c, d, e⟩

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
  rw [mK_zero_before L hz _ 16 (fun _ _ => rfl), mdec_zero, ite_self, mprop_zero]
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
