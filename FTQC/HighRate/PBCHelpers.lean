/-
# Helpers for Single-Code Adaptive PBC & Non-Clifford Born Analysis (Stage 5)

Provides two reusable certified proof engines for `BB18AdaptivePBC`:
1. **`condOutDist_eq_ideal_of_mask`:** any single-fault event `F` (`F.card ≤ 1`) strictly avoiding
   `skipIdxs` satisfies exact `condOutDist = idealDistH` under
   `(chkFHLUTMask n skipIdxs synRows outRows dec C.locs).1 = true`.
2. **`born_quadrant_quarters` & `born_quadrant_cos_pi_8_pos`:** zero-enumeration symbolic proof that
   replacing a leading `.prepT qT` by `.idle qT` decomposes `irunFinalH C` as an interference sum over
   `C_id` and its `xOp qT` shift (`shiftH`), yielding exact `(1/4, 1/4, 1/4, 1/4)` quadrant weights on
   `C_id` and exact `(2 ± √2)/8` (`= (1/2) * cos²/sin²(π/8)`) quadrant probabilities on `C`.
-/
import Mathlib
import FTQC.HighRate.SymmetryDP

namespace FTQC
namespace HR

open Q Finset

/-! ## Operational single-fault invariance outside skipped preparation mask -/

section MaskFT

/-- Any fault set `F` with `F.card ≤ 1` whose location avoids `skipIdxs` reproduces `idealDistH`
exactly under `chkFHLUTMask` and `detsOKH`. -/
theorem condOutDist_eq_ideal_of_mask {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true) (h0 : dec 0 = 0)
    (skipIdxs : List ℕ)
    (hdp : (chkFHLUTMask n skipIdxs synRows outRows dec C.locs).1 = true)
    {E : Type*} [Fintype E]
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (F : Finset (LocH C)) (hFcard : F.card ≤ 1)
    (hFskip : ∀ ℓ ∈ F, ℓ.val ∉ skipIdxs)
    (e0 : E → ℂ) (he0 : ∑ e : E, ‖e0 e‖ ^ 2 = 1)
    (o : Pat outRows.length) :
    condOutDist C adv F e0 (linearDec synRows outRows dec) o =
      idealDistH C (linearDec synRows outRows dec) o := by
  by_cases hFe : F = ∅
  · subst hFe
    apply condOutDist_eq_ideal_of_good C hC hord adv hadv ∅ e0 he0 (linearDec synRows outRows dec)
    intro σ hσ r0 hr0
    have hσ0 : σ = 0 := funext fun j => by
      by_cases hjl : j < C.locs.length
      · exact (hσ j).1 hjl (Finset.notMem_empty _)
      · exact (hσ j).2.1 (by omega)
    have hU0 : (frameH C σ 0 C.locs.length).1 = 0 := by
      rw [hσ0]
      change (frameH C (fun _ => 0) 0 C.locs.length).1 = 0
      rw [frameH_zero_zero]; rfl
    rw [hU0, add_zero]
  · obtain ⟨ℓ, hℓF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
    have hFeq : F = {ℓ} := Finset.Subset.antisymm
      (fun x hx => Finset.mem_singleton.mpr (Finset.card_le_one.mp hFcard x hx ℓ hℓF))
      (Finset.singleton_subset_iff.mpr hℓF)
    subst hFeq
    have hnot : ℓ.val ∉ skipIdxs := hFskip ℓ (Finset.mem_singleton_self _)
    apply condOutDist_eq_ideal_of_good C hC hord adv hadv {ℓ} e0 he0 (linearDec synRows outRows dec)
    intro σ hσ r0 hr0
    have hsyn_r0 : detBits synRows r0 = 0 := by
      rw [← detBits_zero (n := n) synRows]
      apply detBits_congr
      intro w hw
      simp only [dot_zero_right]
      exact detsOKH_sound C hC synRows certs hdet w hw r0 hr0
    set U := (frameH C σ 0 C.locs.length).1
    obtain ⟨k, hk⟩ := ℓ
    have hσeq : σ = fun j => if j = k then σ k else 0 := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · rw [if_neg hj]
        by_cases hjl : j < C.locs.length
        · apply (hσ j).1 hjl
          intro hmem
          simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
          exact hj hmem
        · exact (hσ j).2.1 (by omega)
    obtain ⟨hs1, hs2⟩ := (hσ k).2.2 hk
    have hU : U = (propPatH (C.locs.drop (k + 1)) (σ k)).1 := by
      simp only [U]
      rw [hσeq]
      have := propFromH_eq_pat C k hk (σ k)
      unfold propFromH at this
      rw [this]; simp
    have hdec_eq : dec (detBits synRows U) = detBits outRows U := by
      rw [hU]
      exact chkFHLUTMask_sound n skipIdxs synRows outRows dec C.locs hC
        hdp k hk hnot (σ k).1 (σ k).2
        (fun j hj => by
          simp only [supported, mem_filter, mem_univ, true_and] at hs1
          exact hs1 j (by simpa using hj))
        (fun j hj => by
          simp only [supported, mem_filter, mem_univ, true_and] at hs2
          exact hs2 j (by simpa using hj))
    unfold linearDec
    congr 1
    conv_rhs => rw [hsyn_r0, h0, Nat.xor_zero]
    rw [detBits_add synRows r0 U, hsyn_r0, Nat.zero_xor, hdec_eq, detBits_add,
      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end MaskFT

/-! ## Linearity helpers and `C_id` quadrant Born theorem -/

section BornCosPi8

lemma irunH_smul_vec {n : ℕ} {E : Type*} (C : CircuitH n) (c : ℂ) (ψ : Vec n E) (k : ℕ) :
    irunH C (c • ψ) k = c • irunH C ψ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [irunH_succ, irunH_succ]
    split_ifs
    · rw [ih, OpH.act_smul]
    · exact ih

private lemma update_zero_one_eq_single {n : ℕ} (q : Fin n) :
    Function.update (0 : Pat n) q 1 = single q := by
  funext i
  by_cases hi : i = q
  · subst hi; simp [single]
  · simp [Function.update_of_ne hi, single, Ne.symm hi]

private lemma update_single_zero_eq_zero {n : ℕ} (q : Fin n) :
    Function.update (single q : Pat n) q 0 = 0 := by
  funext i
  by_cases hi : i = q
  · subst hi; simp
  · simp [single, hi]

lemma OpH_act_prepT_init0 {n : ℕ} (q : Fin n) :
    (OpH.prepT q).act (init0 : Vec n Unit) =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (init0 : Vec n Unit) +
        (ω8 / (Real.sqrt 2 : ℂ)) • xOp q (init0 : Vec n Unit) := by
  funext x e
  simp only [OpH.act, tPhase, hadamard, xOp, init0, init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsingle_ne0 : (single q : Pat n) ≠ 0 := by
    intro h; have := congrFun h q; simp [single] at this
  have hup0 : Function.update (0 : Pat n) q 1 = single q := update_zero_one_eq_single q
  have hup1 : Function.update (single q : Pat n) q 0 = 0 := update_single_zero_eq_zero q
  by_cases hx0 : x = 0
  · subst hx0
    have hxq0 : (0 : Pat n) q = 0 := rfl
    have hfx0 : Function.update (0 : Pat n) q 0 = 0 := by funext i; simp
    have h0sq : (0 : Pat n) + single q = single q := zero_add _
    simp [hfx0, hup0, h0sq, hsingle_ne0]
  · by_cases hxs : x = single q
    · subst hxs
      have hxq1 : (single q : Pat n) q = 1 := by simp [single]
      have hfx1 : Function.update (single q : Pat n) q 1 = single q := by
        funext i; by_cases hi : i = q
        · subst hi; simp [single]
        · simp [hi]
      rw [if_neg hx0]
      simp [hxq1, hup1, hfx1, hsingle_ne0, pat_add_self, sgn_one, div_eq_mul_inv]
    · have hu0_ne0 : Function.update x q 0 ≠ 0 := by
        intro h
        apply hxs
        funext i
        by_cases hi : i = q
        · subst hi
          rcases z2_cases (x i) with hx | hx
          · exfalso; apply hx0; funext j
            by_cases hj : j = i
            · subst hj; exact hx
            · have := congrFun h j; simpa [Function.update_of_ne hj] using this
          · simp [hx, single]
        · have := congrFun h i
          simp [hi] at this
          simp [single, hi, this]
      have hu1_ne0 : Function.update x q 1 ≠ 0 := by
        intro h
        have := congrFun h q
        simp at this
      have hxs_ne0 : x + single q ≠ 0 := by
        intro h
        apply hxs
        have := congrArg (· + single q) h
        dsimp only at this
        rw [add_assoc, pat_add_self, add_zero, zero_add] at this
        exact this
      simp [hx0, hu0_ne0, hu1_ne0, hxs_ne0]

lemma pop_single_init0 {n : ℕ} (q : Fin n) (b : Pat n) :
    pop (single q) b (init0 : Vec n Unit) = xOp q (init0 : Vec n Unit) := by
  funext x e
  simp only [pop, xOp, init0, init]
  by_cases h : x = single q
  · subst h
    simp [pat_add_self]
  · have hxadd : x + single q ≠ 0 := by
      intro hz
      have := congrArg (· + single q) hz
      dsimp only at this
      rw [add_assoc, pat_add_self, add_zero, zero_add] at this
      exact h this
    simp [hxadd]

private lemma nat_bit_eq_zero (b : Bool) (k : ℕ) : Nat.bit b k = 0 ↔ b = false ∧ k = 0 := by
  cases b <;> simp [Nat.bit]

lemma all_not_prepT_sound {n : ℕ} (ops : List (OpH n))
    (h : (ops.all fun op => !op.isPrepT) = true) :
    ∀ k (hk : k < ops.length) q, ops.get ⟨k, hk⟩ ≠ .prepT q := by
  intro k hk q hpt
  rw [List.all_eq_true] at h
  have hm := h (ops.get ⟨k, hk⟩) (List.get_mem ops ⟨k, hk⟩)
  rw [hpt] at hm
  simp [OpH.isPrepT] at hm

lemma detsOKH_zero_on_support {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (rows certs : List ℕ) (hdet : detsOKH C.locs rows certs = true)
    (r : Pat n) (hr : irunFinalH C r () ≠ 0) : detBits rows r = 0 := by
  rw [← detBits_zero (n := n) rows]
  apply detBits_congr
  intro w hw
  simp only [dot_zero_right]
  exact detsOKH_sound C hC rows certs hdet w hw r hr

/-- Recursive helper for `xorRowsMask`. -/
def xorRowsMaskAux (coeff idx : ℕ) : List ℕ → ℕ
  | [] => 0
  | rw :: rws => (if coeff.testBit idx then rw else 0) ^^^ xorRowsMaskAux coeff (idx + 1) rws

/-- XOR combination of `rows` selected by bitmask `coeff : ℕ`. -/
def xorRowsMask (rows : List ℕ) (coeff : ℕ) : ℕ :=
  xorRowsMaskAux coeff 0 rows

lemma detBits_eq_zero_forall {n : ℕ} (rows : List ℕ) (r : Pat n)
    (hzero : detBits rows r = 0) : ∀ row ∈ rows, dot (toPat n row) r = 0 := by
  intro row hmem
  induction rows with
  | nil => simp at hmem
  | cons a as ih =>
    unfold detBits at hzero
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hlsb := congrArg (fun k => k % 2) hzero
      rcases z2_cases (dot (toPat n row) r) with h0 | h1
      · exact h0
      · simp [h1] at hlsb
    · have ⟨_, htail⟩ := (nat_bit_eq_zero _ _).mp hzero
      exact ih htail htl

lemma detBits_append_eq_zero {n : ℕ} (r1 r2 : List ℕ) (r : Pat n)
    (h1 : detBits r1 r = 0) (h2 : detBits r2 r = 0) : detBits (r1 ++ r2) r = 0 := by
  induction r1 with
  | nil => simpa using h2
  | cons a as ih =>
    unfold detBits at h1
    have ⟨hb, htl⟩ := (nat_bit_eq_zero _ _).mp h1
    show Nat.bit (decide (dot (toPat n a) r = 1)) (detBits (as ++ r2) r) = 0
    rw [hb, ih htl]
    rfl

lemma dot_xorRowsMaskAux_eq_zero {n : ℕ} (coeff idx : ℕ) (rows : List ℕ) (r : Pat n)
    (hall : ∀ row ∈ rows, dot (toPat n row) r = 0) :
    dot (toPat n (xorRowsMaskAux coeff idx rows)) r = 0 := by
  induction rows generalizing idx with
  | nil => simp [xorRowsMaskAux]
  | cons rw rws ih =>
    simp only [xorRowsMaskAux]
    have hrw : dot (toPat n rw) r = 0 := hall rw List.mem_cons_self
    have hrws := ih (idx + 1) fun x hx => hall x (List.mem_cons_of_mem rw hx)
    rw [toPat_xor, dot_add_left, hrws, add_zero]
    split_ifs
    · exact hrw
    · simp

lemma dot_xorRowsMask_eq_zero {n : ℕ} (rows : List ℕ) (r : Pat n) (hzero : detBits rows r = 0)
    (coeff : ℕ) : dot (toPat n (xorRowsMask rows coeff)) r = 0 :=
  dot_xorRowsMaskAux_eq_zero coeff 0 rows r (detBits_eq_zero_forall rows r hzero)

/-- Two commuting initial-Z symmetry certificates split any `noPrepT` circuit with `outRows.length = 4`
and fixed spectators `2, 3` into exact `(1/4, 1/4, 1/4, 1/4)` ideal Born quadrant probabilities. -/
theorem born_quadrant_quarters {n : ℕ} (C_id : CircuitH n) (hC : CXOkH C_id)
    (hord : prepTOrderOK C_id.locs = true)
    (synRows outRows certs fixed23Certs : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C_id.locs synRows certs = true) (h0 : dec 0 = 0)
    (houtLen : outRows.length = 4)
    (hfixed23 : detsOKH C_id.locs (outRows.drop 2) fixed23Certs = true)
    (cert_out cert_zz : ℕ)
    (hnoPT_out : noPrepT C_id.locs cert_out = true)
    (hnoPT_zz : noPrepT C_id.locs cert_zz = true)
    (hsym_out : (let r := iterNH C_id.locs (0, cert_out, 0)
      detBitsN n synRows r.1 == 0 && detBitsN n outRows r.1 == 1) = true)
    (hsym_zz : (let r := iterNH C_id.locs (0, cert_zz, 0)
      detBitsN n synRows r.1 == 0 && detBitsN n outRows r.1 == 2) = true) :
    let D := linearDec synRows outRows dec
    idealDistH C_id D (toPat outRows.length 0) = (1 / 4 : ℝ) ∧
      idealDistH C_id D (toPat outRows.length 1) = (1 / 4 : ℝ) ∧
      idealDistH C_id D (toPat outRows.length 2) = (1 / 4 : ℝ) ∧
      idealDistH C_id D (toPat outRows.length 3) = (1 / 4 : ℝ) := by
  classical
  set D := linearDec synRows outRows dec
  simp only [Bool.and_eq_true, beq_iff_eq] at hsym_out hsym_zz
  obtain ⟨hsyn_out, hout_out⟩ := hsym_out
  obtain ⟨hsyn_zz, hout_zz⟩ := hsym_zz
  set ax1 := toPat n (iterNH C_id.locs (0, cert_out, 0)).1
  set ax2 := toPat n (iterNH C_id.locs (0, cert_zz, 0)).1
  have hnorm_sym : ∀ (cert : ℕ), noPrepT C_id.locs cert = true →
      ∀ r : Pat n,
        ‖irunFinalH C_id (r + toPat n (iterNH C_id.locs (0, cert, 0)).1) ()‖ ^ 2 =
          ‖irunFinalH C_id r ()‖ ^ 2 := by
    intro cert hnoPT r
    have hguard : PrepTGuard C_id (fun _ => 0) (0, toPat n cert) := by
      apply prepT_unocc_before_of_guard C_id (prepTOrderOK_sound C_id hord)
        (F := ∅) (fun j => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp [supported]⟩)
      intro k hk q hpt
      exact ⟨rfl, noPrepT_sound C_id.locs cert hnoPT k hk q hpt⟩
    have hsh := shiftH C_id hC (fun _ => 0) (0, toPat n cert) hguard
      (init0 : Vec n Unit) C_id.locs.length
    have hpop0 : pop 0 (toPat n cert) (init0 : Vec n Unit) = init0 := by
      funext x e
      by_cases hx : x = 0
      · subst hx; simp [pop, init0, init]
      · simp [pop, init0, init, hx]
    dsimp only at hsh
    rw [hpop0] at hsh
    have hfr := frameH_zero_eq C_id 0 cert C_id.locs.length le_rfl
    have htp0 : toPat n 0 = (0 : Pat n) := by funext i; simp [toPat]
    simp only [List.take_length, toPPH, htp0] at hfr
    rw [hfr.1] at hsh
    have hpt := congrFun (congrFun hsh r) ()
    change irunFinalH C_id r () = _ at hpt
    simp only [pop, Pi.smul_apply, smul_eq_mul] at hpt
    rw [hpt, norm_mul, mul_pow, norm_iPow, one_pow, one_mul, norm_mul, mul_pow]
    have hs1 : ‖(sgn (dot (toPat n (iterNH C_id.locs (0, cert, 0)).2.1)
        (r + toPat n (iterNH C_id.locs (0, cert, 0)).1)) : ℂ)‖ = 1 := by
      rcases z2_cases (dot (toPat n (iterNH C_id.locs (0, cert, 0)).2.1)
        (r + toPat n (iterNH C_id.locs (0, cert, 0)).1)) with h | h <;> simp [sgn, h]
    rw [hs1, one_pow, one_mul]
    rfl
  have hnorm1 := hnorm_sym cert_out hnoPT_out
  have hnorm2 := hnorm_sym cert_zz hnoPT_zz
  have hsupp23 : ∀ r, irunFinalH C_id r () ≠ 0 →
      ∀ i : Fin outRows.length, 2 ≤ i.val → D r i = 0 := by
    intro r hr i hi
    have hsyn_r : detBits synRows r = 0 := detsOKH_zero_on_support C_id hC synRows certs hdet r hr
    unfold D linearDec
    rw [hsyn_r, h0, Nat.xor_zero, toPat_testBit_detBits outRows r i.val i.isLt]
    have hmem : outRows[i.val] ∈ outRows.drop 2 := by
      have hi_drop : i.val - 2 < (outRows.drop 2).length := by simp; omega
      have hget : (outRows.drop 2)[i.val - 2] = outRows[2 + (i.val - 2)] := List.getElem_drop
      have hidx : 2 + (i.val - 2) = i.val := by omega
      have hm := List.getElem_mem hi_drop
      rw [hget] at hm
      simpa [hidx] using hm
    have hdot := detsOKH_sound C_id hC (outRows.drop 2) fixed23Certs hfixed23 _ hmem r hr
    simp [hdot]
  have hD_shift : ∀ (ax : Pat n) (k : ℕ),
      detBits synRows ax = 0 → detBits outRows ax = k →
      ∀ r, irunFinalH C_id r () ≠ 0 →
        D (r + ax) = D r + toPat outRows.length k := by
    intro ax k hsyn_ax hout_ax r hr
    have hsyn_r : detBits synRows r = 0 := detsOKH_zero_on_support C_id hC synRows certs hdet r hr
    unfold D linearDec
    conv_rhs => rw [hsyn_r, h0, Nat.xor_zero]
    rw [detBits_add synRows r ax, hsyn_r, hsyn_ax, Nat.xor_zero, h0, Nat.xor_zero,
      detBits_add outRows r ax, hout_ax, toPat_xor]
  have hD1 : ∀ r, irunFinalH C_id r () ≠ 0 → D (r + ax1) = D r + toPat outRows.length 1 :=
    hD_shift ax1 1 (by rw [detBits_toPat]; exact hsyn_out) (by rw [detBits_toPat]; exact hout_out)
  have hD2 : ∀ r, irunFinalH C_id r () ≠ 0 → D (r + ax2) = D r + toPat outRows.length 2 :=
    hD_shift ax2 2 (by rw [detBits_toPat]; exact hsyn_zz) (by rw [detBits_toPat]; exact hout_zz)
  have hideal_shift : ∀ (ax : Pat n) (m1 m2 : Pat outRows.length)
      (hD : ∀ r, irunFinalH C_id r () ≠ 0 → D (r + ax) = D r + (m1 + m2))
      (hns : ∀ r, ‖irunFinalH C_id (r + ax) ()‖ ^ 2 = ‖irunFinalH C_id r ()‖ ^ 2)
      (hinv : m1 + (m1 + m2) = m2),
      idealDistH C_id D m2 = idealDistH C_id D m1 := by
    intro ax m1 m2 hD hns hinv
    unfold idealDistH
    rw [← Equiv.sum_comp (Equiv.addRight ax)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : irunFinalH C_id r () = 0
    · have hr2 : irunFinalH C_id (r + ax) () = 0 := by
        have hsq := hns r
        rw [hr, norm_zero, zero_pow two_ne_zero] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simp [hr, hr2]
    · change (if D (r + ax) = m2 then ‖irunFinalH C_id (r + ax) ()‖ ^ 2 else 0) =
        (if D r = m1 then ‖irunFinalH C_id r ()‖ ^ 2 else 0)
      rw [hD r hr, hns r]
      have hiff : D r + (m1 + m2) = m2 ↔ D r = m1 := by
        constructor
        · intro h
          have ha := congrArg (· + (m1 + m2)) h
          dsimp only at ha
          rw [add_assoc, pat_add_self, add_zero] at ha
          rw [ha, add_comm m1 m2, ← add_assoc, pat_add_self, zero_add]
        · intro h
          rw [h, hinv]
      by_cases hc : D r = m1
      · rw [if_pos hc, if_pos (hiff.mpr hc)]
      · have hnc : D r + (m1 + m2) ≠ m2 := fun h => hc (hiff.mp h)
        rw [if_neg hc, if_neg hnc]
  have hzero_self : ∀ r, irunFinalH C_id r () ≠ 0 →
      D r = toPat outRows.length 0 ∨ D r = toPat outRows.length 1 ∨
      D r = toPat outRows.length 2 ∨ D r = toPat outRows.length 3 := by
    intro r hr
    have h2 : D r ⟨2, by omega⟩ = 0 := hsupp23 r hr ⟨2, by omega⟩ (le_refl 2)
    have h3 : D r ⟨3, by omega⟩ = 0 := hsupp23 r hr ⟨3, by omega⟩ (show 2 ≤ (3 : ℕ) by omega)
    have htb00 : Nat.testBit 0 0 = false := by decide
    have htb01 : Nat.testBit 0 1 = false := by decide
    have htb02 : Nat.testBit 0 2 = false := by decide
    have htb03 : Nat.testBit 0 3 = false := by decide
    have htb10 : Nat.testBit 1 0 = true := by decide
    have htb11 : Nat.testBit 1 1 = false := by decide
    have htb12 : Nat.testBit 1 2 = false := by decide
    have htb13 : Nat.testBit 1 3 = false := by decide
    have htb20 : Nat.testBit 2 0 = false := by decide
    have htb21 : Nat.testBit 2 1 = true := by decide
    have htb22 : Nat.testBit 2 2 = false := by decide
    have htb23 : Nat.testBit 2 3 = false := by decide
    have htb30 : Nat.testBit 3 0 = true := by decide
    have htb31 : Nat.testBit 3 1 = true := by decide
    have htb32 : Nat.testBit 3 2 = false := by decide
    have htb33 : Nat.testBit 3 3 = false := by decide
    rcases z2_cases (D r ⟨0, by omega⟩) with hb0 | hb0 <;>
      rcases z2_cases (D r ⟨1, by omega⟩) with hb1 | hb1
    · left; funext i; rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := hiv.trans_eq houtLen; interval_cases iv
      · simpa [toPat, htb00] using hb0
      · simpa [toPat, htb01] using hb1
      · simpa [toPat, htb02] using h2
      · simpa [toPat, htb03] using h3
    · right; right; left; funext i; rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := hiv.trans_eq houtLen; interval_cases iv
      · simpa [toPat, htb20] using hb0
      · simpa [toPat, htb21] using hb1
      · simpa [toPat, htb22] using h2
      · simpa [toPat, htb23] using h3
    · right; left; funext i; rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := hiv.trans_eq houtLen; interval_cases iv
      · simpa [toPat, htb10] using hb0
      · simpa [toPat, htb11] using hb1
      · simpa [toPat, htb12] using h2
      · simpa [toPat, htb13] using h3
    · right; right; right; funext i; rcases i with ⟨iv, hiv⟩; have hiv4 : iv < 4 := hiv.trans_eq houtLen; interval_cases iv
      · simpa [toPat, htb30] using hb0
      · simpa [toPat, htb31] using hb1
      · simpa [toPat, htb32] using h2
      · simpa [toPat, htb33] using h3
  have h12eq3 : toPat outRows.length 1 + toPat outRows.length 2 = toPat outRows.length 3 := by
    have h := toPat_xor (n := outRows.length) 1 2
    simpa using h.symm
  have hinv13 : toPat outRows.length 1 + (toPat outRows.length 1 + toPat outRows.length 3) =
      toPat outRows.length 3 := by
    rw [← add_assoc, pat_add_self, zero_add]
  have hadd13 : toPat outRows.length 2 =
      toPat outRows.length 1 + toPat outRows.length 3 := by
    rw [← h12eq3, ← add_assoc, pat_add_self, zero_add]
  have hz0 : toPat outRows.length 0 = 0 := toPat_zero
  have h01 : idealDistH C_id D (toPat outRows.length 1) = idealDistH C_id D (toPat outRows.length 0) :=
    hideal_shift ax1 (toPat outRows.length 0) (toPat outRows.length 1)
      (fun r hr => by rw [hD1 r hr, hz0]; simp)
      hnorm1 (by rw [hz0]; simp)
  have h02 : idealDistH C_id D (toPat outRows.length 2) = idealDistH C_id D (toPat outRows.length 0) :=
    hideal_shift ax2 (toPat outRows.length 0) (toPat outRows.length 2)
      (fun r hr => by rw [hD2 r hr, hz0]; simp)
      hnorm2 (by rw [hz0]; simp)
  have h13 : idealDistH C_id D (toPat outRows.length 3) = idealDistH C_id D (toPat outRows.length 1) :=
    hideal_shift ax2 (toPat outRows.length 1) (toPat outRows.length 3)
      (fun r hr => by rw [hD2 r hr, ← hadd13])
      hnorm2 hinv13
  have hother0 : ∀ o : Pat outRows.length,
      o ≠ toPat outRows.length 0 → o ≠ toPat outRows.length 1 →
      o ≠ toPat outRows.length 2 → o ≠ toPat outRows.length 3 →
      idealDistH C_id D o = 0 := by
    intro o h0' h1' h2' h3'
    unfold idealDistH
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : irunFinalH C_id r () = 0
    · simp [hr]
    · have hne : D r ≠ o := by
        rcases hzero_self r hr with ho | ho | ho | ho <;> rw [ho] <;>
          first | exact Ne.symm h0' | exact Ne.symm h1' | exact Ne.symm h2' | exact Ne.symm h3'
      rw [if_neg hne]
  have htot := idealDistH_sum_one C_id hC D
  have hsum4 :
      idealDistH C_id D (toPat outRows.length 0) +
      idealDistH C_id D (toPat outRows.length 1) +
      idealDistH C_id D (toPat outRows.length 2) +
      idealDistH C_id D (toPat outRows.length 3) = 1 := by
    let S : Finset (Pat outRows.length) :=
      {toPat outRows.length 0, toPat outRows.length 1, toPat outRows.length 2, toPat outRows.length 3}
    have heqS : (∑ o : Pat outRows.length, idealDistH C_id D o) = ∑ o ∈ S, idealDistH C_id D o := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro o _ hoS
      apply hother0 <;> intro heq <;> apply hoS <;> simp [S, heq]
    have h0ne1 : toPat outRows.length 0 ≠ toPat outRows.length 1 := by
      intro heq; have := congrFun heq ⟨0, by omega⟩; simp [toPat] at this
    have h0ne2 : toPat outRows.length 0 ≠ toPat outRows.length 2 := by
      have htb : Nat.testBit 2 1 = true := by decide
      intro heq; have := congrFun heq ⟨1, by omega⟩; simp [toPat, htb] at this
    have h0ne3 : toPat outRows.length 0 ≠ toPat outRows.length 3 := by
      have htb : Nat.testBit 3 0 = true := by decide
      intro heq; have := congrFun heq ⟨0, by omega⟩; simp [toPat, htb] at this
    have h1ne2 : toPat outRows.length 1 ≠ toPat outRows.length 2 := by
      have htb : Nat.testBit 2 1 = true := by decide
      have htb1 : Nat.testBit 1 1 = false := by decide
      intro heq; have := congrFun heq ⟨1, by omega⟩; simp [toPat, htb, htb1] at this
    have h1ne3 : toPat outRows.length 1 ≠ toPat outRows.length 3 := by
      have htb : Nat.testBit 3 1 = true := by decide
      have htb1 : Nat.testBit 1 1 = false := by decide
      intro heq; have := congrFun heq ⟨1, by omega⟩; simp [toPat, htb, htb1] at this
    have h2ne3 : toPat outRows.length 2 ≠ toPat outRows.length 3 := by
      have htb : Nat.testBit 3 0 = true := by decide
      intro heq; have := congrFun heq ⟨0, by omega⟩; simp [toPat, htb] at this
    rw [heqS] at htot
    simp only [S] at htot
    simp only [hz0] at h0ne1 h0ne2 h0ne3
    rw [Finset.sum_insert (by simp [h0ne1, h0ne2, h0ne3]),
      Finset.sum_insert (by simp [h1ne2, h1ne3]),
      Finset.sum_insert (by simp [h2ne3]),
      Finset.sum_singleton] at htot
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma norm_w8_eq_one : ‖ω8‖ = 1 := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hdiv : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, hs]
  have hnsq : ‖ω8‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simp only [ω8, Complex.normSq_apply, Complex.add_re, Complex.div_ofReal_re,
      Complex.one_re, Complex.I_re, Complex.add_im, Complex.div_ofReal_im, Complex.one_im,
      Complex.I_im, add_zero, zero_add]
    have hsq : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = (1 / Real.sqrt 2) ^ 2 := by ring
    rw [hsq, hdiv]
    norm_num
  nlinarith [norm_nonneg ω8]

lemma re_w8_mul_iPow3 : (ω8 * iPow (3 : Fin 4)).re = 1 / Real.sqrt 2 := by
  simp only [ω8, iPow]
  simp [Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.I_re, Complex.I_im]

lemma norm_w8_mul_iPow3 : ‖ω8 * iPow (3 : Fin 4)‖ = 1 := by
  rw [norm_mul, norm_iPow, mul_one]
  exact norm_w8_eq_one

lemma re_w8_mul_iPow0 : (ω8 * iPow (0 : Fin 4)).re = 1 / Real.sqrt 2 := by
  have hi0 : iPow (0 : Fin 4) = 1 := rfl
  rw [hi0, mul_one]
  simp [ω8, Complex.div_ofReal_re]

lemma norm_w8_mul_iPow0 : ‖ω8 * iPow (0 : Fin 4)‖ = 1 := by
  have hi0 : iPow (0 : Fin 4) = 1 := rfl
  rw [hi0, mul_one]
  exact norm_w8_eq_one

/-- **Zero-enumeration Born interference theorem for `cos²(π/8)` and `sin²(π/8)`:**
When `C.locs = .prepT qT :: rest` and `C_id.locs = .prepZ qT :: rest` (where `C_id` has no
`.prepT` operations and splits uniformly into `(1/4, 1/4, 1/4, 1/4)` across `toPat outRows.length 0..3`),
any certificate `b_cert : ℕ` with `(iterNH C_id.locs (2 ^ qT.val, b_cert, 0)) = (0, bx_f, sg_f)`
whose phase factor `ζ := ω8 * iPow sg_f` satisfies `Complex.re ζ = 1 / √2` and `‖ζ‖ = 1` gives
exact Born probability `(2 + √2)/8` on `dot bx_f r = 0` quadrants and `(2 - √2)/8` on
`dot bx_f r = 1` quadrants. -/
theorem born_quadrant_cos_pi_8_pos {n : ℕ} (C C_id : CircuitH n) (hCid : CXOkH C_id)
    (qT : Fin n) (rest : List (OpH n))
    (hlocsC : C.locs = .prepT qT :: rest) (hlocsId : C_id.locs = .prepZ qT :: rest)
    (hnoPT_id : (C_id.locs.all fun op => !op.isPrepT) = true)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (houtLen : outRows.length = 4)
    (hq0 : idealDistH C_id (linearDec synRows outRows dec) (toPat outRows.length 0) = (1 / 4 : ℝ))
    (hq1 : idealDistH C_id (linearDec synRows outRows dec) (toPat outRows.length 1) = (1 / 4 : ℝ))
    (hq2 : idealDistH C_id (linearDec synRows outRows dec) (toPat outRows.length 2) = (1 / 4 : ℝ))
    (hq3 : idealDistH C_id (linearDec synRows outRows dec) (toPat outRows.length 3) = (1 / 4 : ℝ))
    (b_cert bx_f : ℕ) (sg_f : Fin 4)
    (hiter : iterNH C_id.locs (2 ^ qT.val, b_cert, 0) = (0, bx_f, sg_f))
    (h_re : (ω8 * iPow sg_f).re = 1 / Real.sqrt 2)
    (h_norm_ζ : ‖ω8 * iPow sg_f‖ = 1)
    (useZZ : Bool)
    (hbx_agree : ∀ r : Pat n, irunFinalH C_id r () ≠ 0 →
      dot (toPat n bx_f) r =
        if useZZ then
          linearDec synRows outRows dec r ⟨0, by omega⟩ + linearDec synRows outRows dec r ⟨1, by omega⟩
        else
          linearDec synRows outRows dec r ⟨0, by omega⟩) :
    let D := linearDec synRows outRows dec
    let p_plus : ℝ := (2 + Real.sqrt 2) / 8
    let p_minus : ℝ := (2 - Real.sqrt 2) / 8
    idealDistH C D (toPat outRows.length 0) = p_plus ∧
      idealDistH C D (toPat outRows.length 1) = p_minus ∧
      idealDistH C D (toPat outRows.length 2) = (if useZZ then p_minus else p_plus) ∧
      idealDistH C D (toPat outRows.length 3) = (if useZZ then p_plus else p_minus) := by
  classical
  set D := linearDec synRows outRows dec
  have hdrop_eq : C.locs.drop 1 = rest ∧ C_id.locs.drop 1 = rest := by
    rw [hlocsC, hlocsId]; simp
  have hir_C : irunFinalH C = irunH (opsCircuit rest) ((OpH.prepT qT).act init0) rest.length := by
    unfold irunFinalH
    have hd := irunH_drop C 0 (by rw [hlocsC]; simp) (init0 : Vec n Unit) rest.length
    have hlen1 : 0 + 1 + rest.length = C.locs.length := by rw [hlocsC]; simp; omega
    rw [hlen1] at hd
    rw [hd, hdrop_eq.1]
    have h1 : irunH C (init0 : Vec n Unit) 1 = (OpH.prepT qT).act init0 := by
      rw [irunH_succ, irunH]
      have h0lt : 0 < C.locs.length := by rw [hlocsC]; simp
      rw [dif_pos h0lt]
      have hg0 : C.locs.get ⟨0, h0lt⟩ = .prepT qT := by simp [hlocsC]
      rw [hg0]; rfl
    rw [h1]
  have hir_Id : irunFinalH C_id = irunH (opsCircuit rest) (init0 : Vec n Unit) rest.length := by
    unfold irunFinalH
    have hd := irunH_drop C_id 0 (by rw [hlocsId]; simp) (init0 : Vec n Unit) rest.length
    have hlen1 : 0 + 1 + rest.length = C_id.locs.length := by rw [hlocsId]; simp; omega
    rw [hlen1] at hd
    rw [hd, hdrop_eq.2]
    have h1 : irunH C_id (init0 : Vec n Unit) 1 = (init0 : Vec n Unit) := by
      rw [irunH_succ, irunH]
      have h0lt : 0 < C_id.locs.length := by rw [hlocsId]; simp
      rw [dif_pos h0lt]
      have hg0 : C_id.locs.get ⟨0, h0lt⟩ = .prepZ qT := by simp [hlocsId]
      rw [hg0]; rfl
    rw [h1]
  have hir_xOp : irunH (opsCircuit rest) (xOp qT (init0 : Vec n Unit)) rest.length =
      irunH C_id (xOp qT (init0 : Vec n Unit)) C_id.locs.length := by
    have hd := irunH_drop C_id 0 (by rw [hlocsId]; simp) (xOp qT (init0 : Vec n Unit)) rest.length
    have hlen1 : 0 + 1 + rest.length = C_id.locs.length := by rw [hlocsId]; simp; omega
    rw [hlen1] at hd
    rw [hd, hdrop_eq.2]
    have h1 : irunH C_id (xOp qT (init0 : Vec n Unit)) 1 = xOp qT (init0 : Vec n Unit) := by
      rw [irunH_succ, irunH]
      have h0lt : 0 < C_id.locs.length := by rw [hlocsId]; simp
      rw [dif_pos h0lt]
      have hg0 : C_id.locs.get ⟨0, h0lt⟩ = .prepZ qT := by simp [hlocsId]
      rw [hg0]; rfl
    rw [h1]
  have hC_lin : irunFinalH C =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • irunFinalH C_id +
        (ω8 / (Real.sqrt 2 : ℂ)) • irunH C_id (xOp qT (init0 : Vec n Unit)) C_id.locs.length := by
    rw [hir_C, OpH_act_prepT_init0, irunH_add_vec, irunH_smul_vec, irunH_smul_vec, hir_Id, hir_xOp]
  have hnone := all_not_prepT_sound C_id.locs hnoPT_id
  have hguard' : PrepTGuard C_id (fun _ => 0) (single qT, toPat n b_cert) := by
    intro k hk q hpt
    exact absurd hpt (hnone k hk q)
  have hsh := shiftH C_id hCid (fun _ => 0) (single qT, toPat n b_cert) hguard'
    (init0 : Vec n Unit) C_id.locs.length
  have hpr : prunH C_id (fun _ => 0) (pop (single qT) (toPat n b_cert) (init0 : Vec n Unit))
      C_id.locs.length =
      irunH C_id (pop (single qT) (toPat n b_cert) (init0 : Vec n Unit)) C_id.locs.length := by
    clear hsh
    induction C_id.locs.length with
    | zero => rfl
    | succ k ih =>
      simp only [prunH, irunH_succ]
      split_ifs
      · rw [ih]; exact pop_zero _
      · exact ih
  have hfr : (frameH C_id (fun _ => 0) (single qT, toPat n b_cert) C_id.locs.length =
        (0, toPat n bx_f)) ∧
      phaseH C_id (fun _ => 0) (single qT, toPat n b_cert) C_id.locs.length = sg_f := by
    have hfz := frameH_zero_eq C_id (2 ^ qT.val) b_cert C_id.locs.length le_rfl
    rw [List.take_length, hiter] at hfz
    have htp2 : toPat n (2 ^ qT.val) = single qT := toPat_two_pow qT
    have htp0 : toPat n 0 = (0 : Pat n) := by funext i; simp [toPat]
    simp only [htp2, toPPH, htp0] at hfz
    exact hfz
  dsimp only at hsh
  rw [hpr, hfr.1, hfr.2, pop_single_init0] at hsh
  let ζ : ℂ := ω8 * iPow sg_f
  have hpointwise : ∀ r : Pat n,
      ‖irunFinalH C r ()‖ ^ 2 =
        ‖(1 + ζ * (sgn (dot (toPat n bx_f) r) : ℂ)) / (Real.sqrt 2 : ℂ)‖ ^ 2 *
          ‖irunFinalH C_id r ()‖ ^ 2 := by
    intro r
    have hr := congrFun (congrFun hC_lin r) ()
    rw [hsh] at hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pop, add_zero] at hr
    change irunFinalH C r () =
        (1 / (Real.sqrt 2 : ℂ)) * irunFinalH C_id r () +
          (ω8 / (Real.sqrt 2 : ℂ)) *
            (iPow sg_f * ((sgn (dot (toPat n bx_f) r) : ℂ) * irunFinalH C_id r ())) at hr
    have hfact :
        ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * irunFinalH C_id r () +
          (ω8 / (Real.sqrt 2 : ℂ)) *
            (iPow sg_f * ((sgn (dot (toPat n bx_f) r) : ℂ) * irunFinalH C_id r ())) =
        ((1 + ζ * (sgn (dot (toPat n bx_f) r) : ℂ)) / (Real.sqrt 2 : ℂ)) *
          irunFinalH C_id r () := by
      dsimp only [ζ]; ring
    rw [hr, hfact, norm_mul, mul_pow]
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2rt : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmag_sq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, h_norm_ζ, one_pow]
  have hsq_pos : ‖(1 + ζ * (sgn (0 : ZMod 2) : ℂ)) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
      (2 + Real.sqrt 2) / 2 := by
    rw [sgn_zero, mul_one, norm_div, div_pow, Complex.sq_norm,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), hs2]
    have hns : Complex.normSq (1 + ζ) = 1 + 2 * ζ.re + Complex.normSq ζ := by
      simp [Complex.normSq_apply]; ring
    rw [hns, h_re, hmag_sq, show 2 * (1 / Real.sqrt 2) = 2 / Real.sqrt 2 by ring, h2rt]
    ring
  have hsq_neg : ‖(1 + ζ * (sgn (1 : ZMod 2) : ℂ)) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
      (2 - Real.sqrt 2) / 2 := by
    rw [sgn_one, mul_neg, mul_one,
      norm_div, div_pow, Complex.sq_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), hs2]
    have hns : Complex.normSq (1 + -ζ) = 1 - 2 * ζ.re + Complex.normSq ζ := by
      simp [Complex.normSq_apply]; ring
    rw [hns, h_re, hmag_sq, show 2 * (1 / Real.sqrt 2) = 2 / Real.sqrt 2 by ring, h2rt]
    ring
  have hcompute : ∀ (k : ℕ) (hk : k < 4) (s : ZMod 2)
      (hs : ∀ r, irunFinalH C_id r () ≠ 0 → D r = toPat outRows.length k →
        dot (toPat n bx_f) r = s),
      idealDistH C D (toPat outRows.length k) =
        (if s = 0 then (2 + Real.sqrt 2) / 8 else (2 - Real.sqrt 2) / 8) := by
    intro k hk s hs
    unfold idealDistH
    have heq_sum : ∑ r : Pat n, (if D r = toPat outRows.length k then ‖irunFinalH C r ()‖ ^ 2 else 0) =
        (if s = 0 then (2 + Real.sqrt 2) / 2 else (2 - Real.sqrt 2) / 2) *
          idealDistH C_id D (toPat outRows.length k) := by
      unfold idealDistH
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hir : irunFinalH C_id r () = 0
      · rw [hpointwise r, hir]; simp
      · by_cases hdr : D r = toPat outRows.length k
        · simp only [hdr, ↓reduceIte]
          rw [hpointwise r, hs r hir hdr]
          rcases z2_cases s with hsz | hso
          · rw [hsz, if_pos rfl, hsq_pos]
          · rw [hso, if_neg (by decide), hsq_neg]
        · simp [hdr]
    rw [heq_sum]
    have hq_val : idealDistH C_id D (toPat outRows.length k) = (1 / 4 : ℝ) := by
      interval_cases k
      · exact hq0
      · exact hq1
      · exact hq2
      · exact hq3
    rw [hq_val]
    rcases z2_cases s with hsz | hso
    · rw [hsz]; simp; ring
    · rw [hso]; simp; ring
  have htb11 : Nat.testBit 1 1 = false := by decide
  have htb21 : Nat.testBit 2 1 = true := by decide
  have htb30 : Nat.testBit 3 0 = true := by decide
  have htb31 : Nat.testBit 3 1 = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hcompute 0 (by omega) 0 (fun r hir hdr => by
      rw [hbx_agree r hir, hdr]
      have h00 : toPat outRows.length 0 ⟨0, by omega⟩ = 0 := by simp [toPat]
      have h01 : toPat outRows.length 0 ⟨1, by omega⟩ = 0 := by simp [toPat]
      cases useZZ <;> simp [h00, h01])
    simpa using this
  · have := hcompute 1 (by omega) 1 (fun r hir hdr => by
      rw [hbx_agree r hir, hdr]
      have h10 : toPat outRows.length 1 ⟨0, by omega⟩ = 1 := by simp [toPat]
      have h11 : toPat outRows.length 1 ⟨1, by omega⟩ = 0 := by simp [toPat, htb11]
      cases useZZ <;> simp [h10, h11])
    simpa using this
  · have := hcompute 2 (by omega) (if useZZ then 1 else 0) (fun r hir hdr => by
      rw [hbx_agree r hir, hdr]
      have h20 : toPat outRows.length 2 ⟨0, by omega⟩ = 0 := by simp [toPat]
      have h21 : toPat outRows.length 2 ⟨1, by omega⟩ = 1 := by simp [toPat, htb21]
      cases useZZ <;> simp [h20, h21])
    cases useZZ <;> simpa using this
  · have := hcompute 3 (by omega) (if useZZ then 0 else 1) (fun r hir hdr => by
      rw [hbx_agree r hir, hdr]
      have h30 : toPat outRows.length 3 ⟨0, by omega⟩ = 1 := by simp [toPat, htb30]
      have h31 : toPat outRows.length 3 ⟨1, by omega⟩ = 1 := by simp [toPat, htb31]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      cases useZZ <;> simp [h30, h31, h11])
    cases useZZ <;> simpa using this

end BornCosPi8

/-! ## Causal No-Signaling & Joint `(Branch, Output)` Mask FT -/

section CausalNoSignaling

/-- Projection onto computational-basis strings satisfying `f x = b`. -/
def projBool {n : ℕ} {E : Type*} (f : Pat n → Bool) (b : Bool) (ψ : Vec n E) : Vec n E :=
  fun x e => if f x = b then ψ x e else 0

lemma nsq_projBool_sum {n : ℕ} {E : Type*} [Fintype E]
    (f : Pat n → Bool) (ψ : Vec n E) :
    nsq (projBool f false ψ) + nsq (projBool f true ψ) = nsq ψ := by
  unfold nsq projBool
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases f x <;> simp

lemma sum_recProbH_if_eq_nsq_projBool {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C)) (e0 : E → ℂ)
    (f : Pat n → Bool) (b : Bool) :
    (∑ r : Pat n, if f r = b then recProbH C adv F e0 r else 0) =
      nsq (projBool f b (finalH C adv F e0)) := by
  unfold recProbH nsq projBool
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : f r = b
  · simp [h]
  · simp [h]

lemma projBool_opAct_comm {n : ℕ} {E : Type*} (op : OpH n) (S : List (Fin n))
    (f : Pat n → Bool) (b : Bool)
    (hf : ∀ x y : Pat n, (∀ q ∈ S, x q = y q) → f x = f y)
    (hdisj : ∀ q ∈ op.qubits, q ∉ S) (ψ : Vec n E) :
    projBool f b (op.act ψ) = op.act (projBool f b ψ) := by
  cases op with
  | prepZ _ | idle _ | measZ _ => rfl
  | prepX q =>
    funext x e
    have hq : q ∉ S := hdisj q (by simp [OpH.qubits])
    have h0 : f (Function.update x q 0) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    have h1 : f (Function.update x q 1) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    simp only [OpH.act, projBool, hadamard, h0, h1]
    split_ifs <;> ring
  | hGate q =>
    funext x e
    have hq : q ∉ S := hdisj q (by simp [OpH.qubits])
    have h0 : f (Function.update x q 0) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    have h1 : f (Function.update x q 1) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    simp only [OpH.act, projBool, hadamard, h0, h1]
    split_ifs <;> ring
  | measX q =>
    funext x e
    have hq : q ∉ S := hdisj q (by simp [OpH.qubits])
    have h0 : f (Function.update x q 0) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    have h1 : f (Function.update x q 1) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    simp only [OpH.act, projBool, hadamard, h0, h1]
    split_ifs <;> ring
  | prepT q =>
    funext x e
    have hq : q ∉ S := hdisj q (by simp [OpH.qubits])
    have h0 : f (Function.update x q 0) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    have h1 : f (Function.update x q 1) = f x :=
      hf _ _ fun q' hq' => Function.update_of_ne (fun heq => by subst heq; exact hq hq') _ _
    simp only [OpH.act, projBool, tPhase, hadamard, h0, h1]
    split_ifs <;> ring
  | sGate q =>
    funext x e; simp only [OpH.act, projBool, sPhase]; split_ifs <;> ring
  | sdgGate q =>
    funext x e; simp only [OpH.act, projBool, sdgPhase]; split_ifs <;> ring
  | zGate q =>
    funext x e; simp only [OpH.act, projBool, zOp]; split_ifs <;> ring
  | xGate q =>
    funext x e
    have hq : q ∉ S := hdisj q (by simp [OpH.qubits])
    have hx : f (x + single q) = f x := hf _ _ fun q' hq' => by
      have hne : q' ≠ q := fun heq => by subst heq; exact hq hq'
      simp [Pi.add_apply, single, hne]
    simp only [OpH.act, projBool, xOp, hx]
  | cx c t =>
    funext x e
    have ht : t ∉ S := hdisj t (by simp [OpH.qubits])
    have hx : f (cxmap c t x) = f x := hf _ _ fun q' hq' => by
      have hne : q' ≠ t := fun heq => by subst heq; exact ht hq'
      simp [cxmap, Pi.add_apply, single, hne]
    simp only [OpH.act, projBool, hx]

lemma projBool_localOp_comm {n : ℕ} {E : Type*} [Fintype E] (K : LocalOp n E)
    (S : List (Fin n)) (f : Pat n → Bool) (b : Bool)
    (hf : ∀ x y : Pat n, (∀ q ∈ S, x q = y q) → f x = f y)
    (hdisj : ∀ q ∈ K.A, q ∉ S) (ψ : Vec n E) :
    projBool f b (K.act ψ) = K.act (projBool f b ψ) := by
  funext x e
  simp only [projBool, LocalOp.act]
  have harg : ∀ a ∈ supported K.A, f (x - proj K.A x + a) = f x := by
    intro a ha
    apply hf
    intro q hqS
    have hqA : q ∉ K.A := fun hm => hdisj q hm hqS
    simp only [supported, mem_filter, mem_univ, true_and] at ha
    simp [Pi.add_apply, Pi.sub_apply, proj, hqA, ha q hqA]
  by_cases hfx : f x = b
  · rw [if_pos hfx]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun e' _ => ?_
    rw [if_pos ((harg a ha).trans hfx)]
  · rw [if_neg hfx]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun e' _ => ?_
    rw [if_neg (by rw [harg a ha]; exact hfx), mul_zero]

lemma projBool_stepKH_comm {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (adv : AdversaryH C E) (hadv : adv.Valid) (F : Finset (LocH C))
    (S : List (Fin n)) (f : Pat n → Bool) (b : Bool)
    (hf : ∀ x y : Pat n, (∀ q ∈ S, x q = y q) → f x = f y)
    (k : ℕ) (hdisj : ∀ h : k < C.locs.length, ∀ q ∈ (C.locs.get ⟨k, h⟩).qubits, q ∉ S)
    (ψ : Vec n E) :
    projBool f b (stepKH C adv F k ψ) = stepKH C adv F k (projBool f b ψ) := by
  simp only [stepKH]
  split_ifs with hk hF
  · rw [projBool_localOp_comm (adv F ⟨k, hk⟩) S f b hf (by
        intro q hq; rw [(hadv F ⟨k, hk⟩).1] at hq
        exact hdisj hk q (List.mem_toFinset.mp hq)),
      projBool_opAct_comm (C.locs.get ⟨k, hk⟩) S f b hf (hdisj hk)]
  · exact projBool_opAct_comm (C.locs.get ⟨k, hk⟩) S f b hf (hdisj hk) ψ
  · rfl

lemma nsq_stepKH {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (hC : CXOkH C) (adv : AdversaryH C E) (hadv : adv.Valid)
    (F : Finset (LocH C)) (k : ℕ) (ψ : Vec n E) :
    nsq (stepKH C adv F k ψ) = nsq ψ := by
  simp only [stepKH]
  have hop : ∀ (h : k < C.locs.length), ∀ c t, C.locs.get ⟨k, h⟩ = .cx c t → c ≠ t :=
    fun h c t hct => hC _ (List.get_mem _ _) c t hct
  split_ifs with h hF
  · rw [(hadv F ⟨k, h⟩).2, OpH.nsq_act _ (hop h)]
  · rw [OpH.nsq_act _ (hop h)]
  · rfl

/-- **Quantum Causal No-Signaling Theorem:** if a Boolean predicate `f` depends only on qubits
in `S` and no gate at locations `≥ L₀` touches `S`, then the post-circuit outcome weight of
`{r | f r = b}` under any valid correlated adversary equals the squared norm of the `L₀`-prefix
state projected onto `f x = b`. -/
theorem recProbH_branch_sum_eq_nsq_prefix {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (hC : CXOkH C) (adv : AdversaryH C E) (hadv : adv.Valid)
    (F : Finset (LocH C)) (e0 : E → ℂ)
    (S : List (Fin n)) (f : Pat n → Bool) (b : Bool)
    (hf : ∀ x y : Pat n, (∀ q ∈ S, x q = y q) → f x = f y)
    (L₀ : ℕ) (hL₀ : L₀ ≤ C.locs.length)
    (hdisj : ∀ k (hk : k < C.locs.length), L₀ ≤ k → ∀ q ∈ (C.locs.get ⟨k, hk⟩).qubits, q ∉ S) :
    (∑ r : Pat n, if f r = b then recProbH C adv F e0 r else 0) =
      nsq (projBool f b (runKH C adv F (init e0) L₀)) := by
  rw [sum_recProbH_if_eq_nsq_projBool]
  unfold finalH
  have hstep : ∀ k, L₀ ≤ k →
      nsq (projBool f b (runKH C adv F (init e0) k)) =
        nsq (projBool f b (runKH C adv F (init e0) L₀)) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, runKH,
        projBool_stepKH_comm C adv hadv F S f b hf _ (fun h => hdisj _ h (by omega)),
        nsq_stepKH C hC adv hadv F]
      exact ih (by omega)
  exact hstep C.locs.length hL₀

/-- Prefix agreement of noisy state trajectories between two circuits sharing their first `L₀`
locations when fault sets and local fault operators agree on `< L₀`. -/
theorem runKH_prefix_eq {n : ℕ} {E : Type*} [Fintype E]
    (C0 C1 : CircuitH n) (L₀ : ℕ) (hL0 : L₀ ≤ C0.locs.length) (hL1 : L₀ ≤ C1.locs.length)
    (htake : C0.locs.take L₀ = C1.locs.take L₀)
    (adv0 : AdversaryH C0 E) (adv1 : AdversaryH C1 E)
    (F0 : Finset (LocH C0)) (F1 : Finset (LocH C1))
    (hF_agree : ∀ k (hk0 : k < L₀),
      ((⟨k, lt_of_lt_of_le hk0 hL0⟩ : LocH C0) ∈ F0 ↔
        (⟨k, lt_of_lt_of_le hk0 hL1⟩ : LocH C1) ∈ F1))
    (hadv_agree : ∀ k (hk0 : k < L₀),
      adv0 F0 ⟨k, lt_of_lt_of_le hk0 hL0⟩ = adv1 F1 ⟨k, lt_of_lt_of_le hk0 hL1⟩)
    (ψ0 : Vec n E) (k : ℕ) (hk : k ≤ L₀) :
    runKH C0 adv0 F0 ψ0 k = runKH C1 adv1 F1 ψ0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkl : k < L₀ := by omega
    have hk0 : k < C0.locs.length := lt_of_lt_of_le hkl hL0
    have hk1 : k < C1.locs.length := lt_of_lt_of_le hkl hL1
    have hget : C0.locs.get ⟨k, hk0⟩ = C1.locs.get ⟨k, hk1⟩ := by
      have h0 : C0.locs.get ⟨k, hk0⟩ = (C0.locs.take L₀)[k]'(by simp [hL0, hkl]) := by
        simp [List.getElem_take]
      have h1 : C1.locs.get ⟨k, hk1⟩ = (C1.locs.take L₀)[k]'(by simp [hL1, hkl]) := by
        simp [List.getElem_take]
      rw [h0, h1]
      congr 1
    simp only [runKH, stepKH, hk0, hk1, dif_pos, ih (by omega), hget]
    have hmem := hF_agree k hkl
    have ha := hadv_agree k hkl
    by_cases hf0 : (⟨k, hk0⟩ : LocH C0) ∈ F0
    · have hf1 : (⟨k, hk1⟩ : LocH C1) ∈ F1 := hmem.mp hf0
      simp [hf0, hf1, ha]
    · have hf1 : (⟨k, hk1⟩ : LocH C1) ∉ F1 := fun h => hf0 (hmem.mpr h)
      simp [hf0, hf1]

/-- Joint `(branch, output)` single-fault invariance under dual LUT checks (`D` and `w0Branch`). -/
theorem condJoint_eq_ideal_of_masks {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs fixed23Certs w0SynRows w0Certs : List ℕ) (dec w0Dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true)
    (hfixed23 : detsOKH C.locs (outRows.drop 2) fixed23Certs = true)
    (hw0det : detsOKH C.locs w0SynRows w0Certs = true)
    (h0 : dec 0 = 0) (hw0_0 : w0Dec 0 = 0) (houtLen : outRows.length = 4)
    (skipIdxs : List ℕ)
    (hdp : (chkFHLUTMask n skipIdxs synRows outRows dec C.locs).1 = true)
    (hw0dp : (chkFHLUTMask n skipIdxs w0SynRows [outRows[1]'(by omega)] w0Dec C.locs).1 = true)
    {E : Type*} [Fintype E]
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (F : Finset (LocH C)) (hFcard : F.card ≤ 1)
    (hFskip : ∀ ℓ ∈ F, ℓ.val ∉ skipIdxs)
    (e0 : E → ℂ) (he0 : ∑ e : E, ‖e0 e‖ ^ 2 = 1)
    (b0 : Bool) (y : ZMod 2) :
    (∑ r : Pat n,
      if (linearDec w0SynRows [outRows[1]'(by omega)] w0Dec r ⟨0, by simp⟩ == 1) = b0 ∧
         linearDec synRows outRows dec r ⟨0, by omega⟩ = y
      then recProbH C adv F e0 r else 0) =
      idealDistH C (linearDec synRows outRows dec)
        (toPat outRows.length ((if y = 1 then 1 else 0) + (if b0 then 2 else 0))) := by
  classical
  let w0B : Pat n → Bool := fun r =>
    linearDec w0SynRows [outRows[1]'(by omega)] w0Dec r ⟨0, by simp⟩ == 1
  let D : Pat n → Pat outRows.length := linearDec synRows outRows dec
  let D_proj : Pat n → Bool × ZMod 2 := fun r => (w0B r, D r ⟨0, by omega⟩)
  have hcond_eq :
      (∑ r : Pat n, if w0B r = b0 ∧ D r ⟨0, by omega⟩ = y then recProbH C adv F e0 r else 0) =
        condOutDist C adv F e0 D_proj (b0, y) := by
    unfold condOutDist
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [D_proj, Prod.ext_iff]
  have hideal_proj :
      condOutDist C adv F e0 D_proj (b0, y) = idealDistH C D_proj (b0, y) := by
    by_cases hFe : F = ∅
    · subst hFe
      apply condOutDist_eq_ideal_of_good C hC hord adv hadv ∅ e0 he0 D_proj
      intro σ hσ r0 hr0
      have hσ0 : σ = 0 := funext fun j => by
        by_cases hjl : j < C.locs.length
        · exact (hσ j).1 hjl (Finset.notMem_empty _)
        · exact (hσ j).2.1 (by omega)
      have hU0 : (frameH C σ 0 C.locs.length).1 = 0 := by
        rw [hσ0]
        change (frameH C (fun _ => 0) 0 C.locs.length).1 = 0
        rw [frameH_zero_zero]; rfl
      rw [hU0, add_zero]
    · obtain ⟨ℓ, hℓF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have hFeq : F = {ℓ} := Finset.Subset.antisymm
        (fun x hx => Finset.mem_singleton.mpr (Finset.card_le_one.mp hFcard x hx ℓ hℓF))
        (Finset.singleton_subset_iff.mpr hℓF)
      subst hFeq
      have hnot : ℓ.val ∉ skipIdxs := hFskip ℓ (Finset.mem_singleton_self _)
      apply condOutDist_eq_ideal_of_good C hC hord adv hadv {ℓ} e0 he0 D_proj
      intro σ hσ r0 hr0
      set U := (frameH C σ 0 C.locs.length).1
      obtain ⟨k, hk⟩ := ℓ
      have hσeq : σ = fun j => if j = k then σ k else 0 := by
        funext j
        by_cases hj : j = k
        · simp [hj]
        · rw [if_neg hj]
          by_cases hjl : j < C.locs.length
          · apply (hσ j).1 hjl
            intro hmem
            simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
            exact hj hmem
          · exact (hσ j).2.1 (by omega)
      obtain ⟨hs1, hs2⟩ := (hσ k).2.2 hk
      have hU : U = (propPatH (C.locs.drop (k + 1)) (σ k)).1 := by
        simp only [U]; rw [hσeq]
        have := propFromH_eq_pat C k hk (σ k)
        unfold propFromH at this; rw [this]; simp
      have hsyn_r0 : detBits synRows r0 = 0 := detsOKH_zero_on_support C hC synRows certs hdet r0 hr0
      have hw0_r0 : detBits w0SynRows r0 = 0 := detsOKH_zero_on_support C hC w0SynRows w0Certs hw0det r0 hr0
      have hdec_eq : dec (detBits synRows U) = detBits outRows U := by
        rw [hU]
        exact chkFHLUTMask_sound n skipIdxs synRows outRows dec C.locs hC
          hdp k hk hnot (σ k).1 (σ k).2
          (fun j hj => by simp only [supported, mem_filter, mem_univ, true_and] at hs1; exact hs1 j (by simpa using hj))
          (fun j hj => by simp only [supported, mem_filter, mem_univ, true_and] at hs2; exact hs2 j (by simpa using hj))
      have hw0dec_eq : w0Dec (detBits w0SynRows U) = detBits [outRows[1]'(by omega)] U := by
        rw [hU]
        exact chkFHLUTMask_sound n skipIdxs w0SynRows [outRows[1]'(by omega)] w0Dec C.locs hC
          hw0dp k hk hnot (σ k).1 (σ k).2
          (fun j hj => by simp only [supported, mem_filter, mem_univ, true_and] at hs1; exact hs1 j (by simpa using hj))
          (fun j hj => by simp only [supported, mem_filter, mem_univ, true_and] at hs2; exact hs2 j (by simpa using hj))
      have hD_eq : D (r0 + U) = D r0 := by
        unfold D linearDec; congr 1
        conv_rhs => rw [hsyn_r0, h0, Nat.xor_zero]
        rw [detBits_add synRows r0 U, hsyn_r0, Nat.zero_xor, hdec_eq, detBits_add,
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hw0_lin : linearDec w0SynRows [outRows[1]'(by omega)] w0Dec (r0 + U) =
          linearDec w0SynRows [outRows[1]'(by omega)] w0Dec r0 := by
        unfold linearDec; congr 1
        conv_rhs => rw [hw0_r0, hw0_0, Nat.xor_zero]
        rw [detBits_add w0SynRows r0 U, hw0_r0, Nat.zero_xor, hw0dec_eq, detBits_add,
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hw0_eq : w0B (r0 + U) = w0B r0 := by
        simp only [w0B, hw0_lin]
      exact Prod.ext hw0_eq (by simp only [D_proj, hD_eq])
  rw [hcond_eq, hideal_proj]
  unfold idealDistH
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : irunFinalH C r () = 0
  · simp [hr]
  · have hsyn0 : detBits synRows r = 0 := detsOKH_zero_on_support C hC synRows certs hdet r hr
    have hw0_0' : detBits w0SynRows r = 0 := detsOKH_zero_on_support C hC w0SynRows w0Certs hw0det r hr
    have hsupp23 : ∀ i : Fin outRows.length, 2 ≤ i.val → D r i = 0 := by
      intro i hi
      unfold D linearDec
      rw [hsyn0, h0, Nat.xor_zero, toPat_testBit_detBits outRows r i.val i.isLt]
      have hmem : outRows[i.val] ∈ outRows.drop 2 := by
        have hi_drop : i.val - 2 < (outRows.drop 2).length := by simp; omega
        have hget : (outRows.drop 2)[i.val - 2] = outRows[2 + (i.val - 2)] := List.getElem_drop
        have hidx : 2 + (i.val - 2) = i.val := by omega
        have hm := List.getElem_mem hi_drop
        rw [hget] at hm
        simpa [hidx] using hm
      have hdot := detsOKH_sound C hC (outRows.drop 2) fixed23Certs hfixed23 _ hmem r hr
      simp [hdot]
    have hw0_eq_b1 : w0B r = (D r ⟨1, by omega⟩ == 1) := by
      have hleft : w0B r = (dot (toPat n (outRows[1]'(by omega))) r == 1) := by
        unfold w0B linearDec
        rw [hw0_0', hw0_0, Nat.xor_zero, toPat_testBit_detBits]
        rcases z2_cases (dot (toPat n (outRows[1]'(by omega))) r) with h | h <;> simp [h]
      have hright : D r ⟨1, by omega⟩ = dot (toPat n (outRows[1]'(by omega))) r := by
        unfold D linearDec
        rw [hsyn0, h0, Nat.xor_zero, toPat_testBit_detBits]
        rcases outRows with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, tl⟩⟩⟩⟩ <;>
          simp only [List.length_nil, List.length_cons] at houtLen
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · have htl : tl = [] := List.length_eq_zero_iff.mp (by omega)
          subst htl
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rcases z2_cases (dot (toPat n x0) r) with h0d | h0d <;>
            rcases z2_cases (dot (toPat n x1) r) with h1d | h1d <;>
            simp [h1d]
      rw [hleft, hright]
    have hiff : D_proj r = (b0, y) ↔
        D r = toPat outRows.length ((if y = 1 then 1 else 0) + (if b0 then 2 else 0)) := by
      simp only [D_proj, Prod.ext_iff, hw0_eq_b1]
      have h2 := hsupp23 ⟨2, by omega⟩ (le_refl 2)
      have h3 := hsupp23 ⟨3, by omega⟩ (show 2 ≤ (3 : ℕ) by omega)
      constructor
      · rintro ⟨hb, hy⟩
        funext i
        rcases i with ⟨iv, hiv⟩
        have hiv4 : iv < 4 := hiv.trans_eq houtLen
        have hb' : D r ⟨1, by omega⟩ = if b0 then 1 else 0 := by
          rcases z2_cases (D r ⟨1, by omega⟩) with h | h <;> cases b0 <;> simp_all
        have hy' : D r ⟨0, by omega⟩ = if y = 1 then 1 else 0 := by
          rw [hy]; rcases z2_cases y with rfl | rfl <;> simp
        interval_cases iv
        · rw [hy']; cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp [toPat]
        · rw [hb']; cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp [toPat] <;> decide
        · rw [h2]; cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp [toPat] <;> decide
        · rw [h3]; cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp [toPat] <;> decide
      · intro hDr
        have h0eq := congrFun hDr ⟨0, by omega⟩
        have h1eq := congrFun hDr ⟨1, by omega⟩
        simp only [toPat] at h0eq h1eq
        constructor
        · rw [h1eq]
          cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp <;> decide
        · rw [h0eq]
          cases b0 <;> rcases z2_cases y with rfl | rfl <;> simp
    by_cases hL : D_proj r = (b0, y)
    · rw [if_pos hL, if_pos (hiff.mp hL)]
    · rw [if_neg hL, if_neg (fun h => hL (hiff.mpr h))]

end CausalNoSignaling

section PackedFastOps

private def unpackOp? (n code : ℕ) : Option (OpH n) :=
  let tag := code % 16
  let q1 := (code / 16) % 4096
  let q2 := code / 65536
  if h1 : q1 < n then
    match tag with
    | 0  => some (.prepZ ⟨q1, h1⟩)
    | 1  => some (.prepX ⟨q1, h1⟩)
    | 2  => some (.prepT ⟨q1, h1⟩)
    | 3  => some (.hGate ⟨q1, h1⟩)
    | 4  => some (.sGate ⟨q1, h1⟩)
    | 5  => some (.sdgGate ⟨q1, h1⟩)
    | 6  => some (.xGate ⟨q1, h1⟩)
    | 7  => some (.zGate ⟨q1, h1⟩)
    | 8  => if h2 : q2 < n then some (.cx ⟨q1, h1⟩ ⟨q2, h2⟩) else none
    | 9  => some (.idle ⟨q1, h1⟩)
    | 10 => some (.measZ ⟨q1, h1⟩)
    | 11 => some (.measX ⟨q1, h1⟩)
    | _  => none
  else none

private lemma unpackOp?_packOp {n : ℕ} (hn : n ≤ 256) (op : OpH n) :
    unpackOp? n (packOp op) = some op := by
  cases op with
  | cx c t =>
    have hc : c.val < 256 := lt_of_lt_of_le c.isLt hn
    have ht : t.val < 256 := lt_of_lt_of_le t.isLt hn
    have hmod : packOp (OpH.cx c t) % 16 = 8 := by simp [packOp]; omega
    have hq1 : (packOp (OpH.cx c t) / 16) % 4096 = c.val := by simp [packOp]; omega
    have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
    simp [unpackOp?, hmod, hq1, hq2, c.isLt, t.isLt]
  | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
    | idle q | measZ q | measX q =>
    have hq : q.val < 256 := lt_of_lt_of_le q.isLt hn
    simp [unpackOp?, packOp,
      show (16 * q.val) % 16 = 0 by omega,
      show (1 + 16 * q.val) % 16 = 1 by omega,
      show (2 + 16 * q.val) % 16 = 2 by omega,
      show (3 + 16 * q.val) % 16 = 3 by omega,
      show (4 + 16 * q.val) % 16 = 4 by omega,
      show (5 + 16 * q.val) % 16 = 5 by omega,
      show (6 + 16 * q.val) % 16 = 6 by omega,
      show (7 + 16 * q.val) % 16 = 7 by omega,
      show (9 + 16 * q.val) % 16 = 9 by omega,
      show (10 + 16 * q.val) % 16 = 10 by omega,
      show (11 + 16 * q.val) % 16 = 11 by omega,
      show (16 * q.val) / 16 = q.val by omega,
      show (1 + 16 * q.val) / 16 = q.val by omega,
      show (2 + 16 * q.val) / 16 = q.val by omega,
      show (3 + 16 * q.val) / 16 = q.val by omega,
      show (4 + 16 * q.val) / 16 = q.val by omega,
      show (5 + 16 * q.val) / 16 = q.val by omega,
      show (6 + 16 * q.val) / 16 = q.val by omega,
      show (7 + 16 * q.val) / 16 = q.val by omega,
      show (9 + 16 * q.val) / 16 = q.val by omega,
      show (10 + 16 * q.val) / 16 = q.val by omega,
      show (11 + 16 * q.val) / 16 = q.val by omega,
      Nat.mod_eq_of_lt (show q.val < 4096 by omega), q.isLt]

lemma packOp_inj {n : ℕ} (hn : n ≤ 256) : Function.Injective (packOp (n := n)) := by
  intro a b h
  have h' := congrArg (unpackOp? n) h
  simpa [unpackOp?_packOp hn] using h'

private lemma list_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _ => rfl
  | a :: t₁, b :: t₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congrArg₂ List.cons (hf h.1) (list_map_inj hf h.2)

/-- Fast packed check that no operation in `ps` is `.prepT`. -/
def packedNoPrepT (ps : List ℕ) : Bool :=
  ps.all fun w => w % 16 != 2

lemma packedNoPrepT_sound {n : ℕ} (_hn : n ≤ 256) (ops : List (OpH n)) {ps : List ℕ}
    (hps : ops.map packOp = ps) (h : packedNoPrepT ps = true) :
    (ops.all fun op => !op.isPrepT) = true := by
  subst hps
  unfold packedNoPrepT at h
  rw [List.all_eq_true] at h ⊢
  intro op hop
  have hm := h (packOp op) (List.mem_map_of_mem hop)
  cases op with
  | prepT q =>
    have hmod : packOp (OpH.prepT q) % 16 = 2 := by simp [packOp]
    simp [hmod] at hm
  | _ => rfl

private lemma packOp_qubits_mem {n : ℕ} (hn : n ≤ 256) (op : OpH n) (q : Fin n)
    (hq : q ∈ op.qubits) :
    (packOp op / 16) % 4096 = q.val ∨
      (packOp op % 16 = 8 ∧ packOp op / 65536 = q.val) := by
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    have ht : t.val < 4096 := lt_of_lt_of_le t.isLt (by omega)
    simp only [OpH.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · left; simp [packOp]; omega
    · right; constructor <;> simp [packOp] <;> omega
  | prepZ r | prepX r | prepT r | hGate r | sGate r | sdgGate r | xGate r | zGate r
    | idle r | measZ r | measX r =>
    have hr : r.val < 4096 := lt_of_lt_of_le r.isLt (by omega)
    simp only [OpH.qubits, List.mem_singleton] at hq
    subst hq; left; simp [packOp]; omega

/-- Fast packed check that operations after `L₀` avoid all qubits in `slots`. -/
def packedW0Disjoint {n : ℕ} (L₀ : ℕ) (slots : List (Fin n)) (ps : List ℕ) : Bool :=
  (ps.drop L₀).all fun w =>
    !((slots.any fun q => (w / 16) % 4096 == q.val) ||
      (w % 16 == 8 && slots.any fun q => w / 65536 == q.val))

lemma packedW0Disjoint_sound {n : ℕ} (hn : n ≤ 256) (L₀ : ℕ) (slots : List (Fin n))
    (ops : List (OpH n)) {ps : List ℕ} (hps : ops.map packOp = ps)
    (h : packedW0Disjoint L₀ slots ps = true) :
    ((ops.drop L₀).all fun op => op.qubits.all fun q => decide (q ∉ slots)) = true := by
  subst hps
  unfold packedW0Disjoint at h
  rw [← List.map_drop, List.all_eq_true] at h
  rw [List.all_eq_true]
  intro op hop
  have hm := h (packOp op) (List.mem_map_of_mem hop)
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    List.any_eq_false, beq_iff_eq] at hm
  rw [List.all_eq_true]
  intro q hq
  rw [decide_eq_true_eq]
  intro hqin
  rcases packOp_qubits_mem hn op q hq with hq1 | ⟨hmod, hq2⟩
  · have := hm.1 q hqin; simp [hq1] at this
  · rcases hm.2 with hne | h2
    · simp [hmod] at hne
    · have := h2 q hqin; simp [hq2] at this

lemma packedPrefix_eq {n : ℕ} (hn : n ≤ 256) (ops0 ops1 : List (OpH n)) {p0 p1 : List ℕ}
    (h0 : ops0.map packOp = p0) (h1 : ops1.map packOp = p1) (L₀ : ℕ)
    (ht : p0.take L₀ = p1.take L₀) : ops0.take L₀ = ops1.take L₀ := by
  rw [← h0, ← h1, ← List.map_take, ← List.map_take] at ht
  exact list_map_inj (packOp_inj hn) ht

lemma packedHead_eq {n : ℕ} (hn : n ≤ 256) (ops opsId : List (OpH n)) {pc pid : List ℕ}
    (hc : ops.map packOp = pc) (hid : opsId.map packOp = pid) (q : Fin n)
    (hheadC : pc.head? = some (packOp (.prepT q)))
    (hheadId : pid.head? = some (packOp (.prepZ q)))
    (htail : pc.tail = pid.tail) :
    ∃ rest : List (OpH n), ops = .prepT q :: rest ∧ opsId = .prepZ q :: rest := by
  cases ops with
  | nil => simp [← hc] at hheadC
  | cons a rest =>
    cases opsId with
    | nil => simp [← hid] at hheadId
    | cons b restId =>
      have ha : packOp a = packOp (.prepT q) := by simpa [← hc] using hheadC
      have hb : packOp b = packOp (.prepZ q) := by simpa [← hid] using hheadId
      have hrt : rest.map packOp = restId.map packOp := by simpa [← hc, ← hid] using htail
      exact ⟨rest, congrArg₂ List.cons (packOp_inj hn ha) rfl,
        congrArg₂ List.cons (packOp_inj hn hb) (list_map_inj (packOp_inj hn) hrt).symm⟩

lemma detsOKH_split_at {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ) (k : ℕ)
    (hlen : rows.length = certs.length)
    (h1 : detsOKH L (rows.take k) (certs.take k) = true)
    (h2 : detsOKH L (rows.drop k) (certs.drop k) = true) :
    detsOKH L rows certs = true := by
  unfold detsOKH at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  have htake : (rows.take k).length = (certs.take k).length := by simp [hlen]
  have hzip : rows.zip certs =
      (rows.take k).zip (certs.take k) ++ (rows.drop k).zip (certs.drop k) := by
    conv_lhs => rw [← List.take_append_drop k rows, ← List.take_append_drop k certs]
    exact List.zip_append htake
  rw [hzip, List.all_append, Bool.and_eq_true]
  exact ⟨⟨h1.1.1, hlen⟩, ⟨h1.2, h2.2⟩⟩

def strictSynBST {α : Type*} (t : SynBST) (f : SynBST → α) : α :=
  match t with
  | .leaf => f .leaf
  | .node k v l r => f (.node k v l r)

@[simp] lemma strictSynBST_eq {α : Type*} (t : SynBST) (f : SynBST → α) :
    strictSynBST t f = f t := by
  cases t <;> rfl

def forceSynBST : SynBST → SynBST
  | .leaf => .leaf
  | .node k v l r =>
      strictSynBST (forceSynBST l) fun l' =>
      strictSynBST (forceSynBST r) fun r' =>
      strictNat k fun k' =>
      strictNat v fun v' =>
      .node k' v' l' r'

@[simp] lemma forceSynBST_eq (t : SynBST) : forceSynBST t = t := by
  induction t with
  | leaf => rfl
  | node k v l r ihl ihr => simp [forceSynBST, ihl, ihr]

def bsetStrict : BTree → ℕ → ℕ → ℕ → BTree
  | .z, 0, _, x => strictNat x fun x' => .nd x' .z .z
  | .z, d + 1, i, x =>
      if i % 2 == 0 then strictBTree (bsetStrict .z d (i / 2) x) fun l' => .nd 0 l' .z
      else strictBTree (bsetStrict .z d (i / 2) x) fun r' => .nd 0 .z r'
  | .nd _ l r, 0, _, x => strictNat x fun x' => .nd x' l r
  | .nd v l r, d + 1, i, x =>
      if i % 2 == 0 then strictBTree (bsetStrict l d (i / 2) x) fun l' => .nd v l' r
      else strictBTree (bsetStrict r d (i / 2) x) fun r' => .nd v l r'

@[simp] lemma bsetStrict_eq (t : BTree) (d i x : ℕ) : bsetStrict t d i x = bset t d i x := by
  induction d generalizing t i with
  | zero => cases t <;> simp [bsetStrict, bset]
  | succ d ih =>
    cases t with
    | z =>
      by_cases hp : i % 2 = 0 <;> simp [bsetStrict, bset, hp, ih]
    | nd v l r =>
      by_cases hp : i % 2 = 0 <;> simp [bsetStrict, bset, hp, ih]

def strictBDSt {α : Type*} (bt : BDSt) (f : BDSt → α) : α :=
  strictBTree bt.1 fun t1 => strictBTree bt.2 fun t2 => f (t1, t2)

@[simp] lemma strictBDSt_eq {α : Type*} (bt : BDSt) (f : BDSt → α) :
    strictBDSt bt f = f bt := by
  rcases bt with ⟨t1, t2⟩
  simp [strictBDSt]

@[inline] def chkSO (bst : SynBST) (s o : ℕ) : Bool :=
  if s == 0 then o == 0 else bst.lookup s == o

private lemma chkSO_eq {bst : SynBST} (h0 : bst.lookup 0 = 0) (s o : ℕ) :
    chkSO bst s o = (bst.lookup s == o) := by
  by_cases hs : s = 0
  · subst hs; simp [chkSO, h0, eq_comm]
  · simp [chkSO, hs]

def chk1Q (bst : SynBST) (btS btO : BDSt) (q : ℕ) : Bool :=
  strictNat (bget btS.1 8 q) fun xs =>
  strictNat (bget btO.1 8 q) fun xo =>
  strictNat (bget btS.2 8 q) fun zs =>
  strictNat (bget btO.2 8 q) fun zo =>
  chkSO bst xs xo && chkSO bst zs zo && chkSO bst (xs ^^^ zs) (xo ^^^ zo)

def chk2Q (bst : SynBST) (btS btO : BDSt) (c t : ℕ) : Bool :=
  strictNat (bget btS.1 8 c) fun xsc =>
  strictNat (bget btO.1 8 c) fun xoc =>
  strictNat (bget btS.2 8 c) fun zsc =>
  strictNat (bget btO.2 8 c) fun zoc =>
  strictNat (bget btS.1 8 t) fun xst =>
  strictNat (bget btO.1 8 t) fun xot =>
  strictNat (bget btS.2 8 t) fun zst =>
  strictNat (bget btO.2 8 t) fun zot =>
  let cList := [(0, 0), (xsc, xoc), (zsc, zoc), (xsc ^^^ zsc, xoc ^^^ zoc)]
  let tList := [(0, 0), (xst, xot), (zst, zot), (xst ^^^ zst, xot ^^^ zot)]
  tList.all fun pt => cList.all fun pc => chkSO bst (pt.1 ^^^ pc.1) (pt.2 ^^^ pc.2)

private lemma chk1Q_eq {bst : SynBST} (h0 : bst.lookup 0 = 0) (btS btO : BDSt) (q : ℕ) :
    chk1Q bst btS btO q =
      (effPairListB btS btO [q]).all (fun p => bst.lookup p.1 == p.2) := by
  simp only [chk1Q, strictNat_eq, chkSO_eq h0, effPairListB, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.all_cons, List.all_nil,
    Bool.and_true, Nat.zero_xor, h0, beq_self_eq_true, Bool.true_and, Bool.and_assoc]

private lemma chk2Q_eq {bst : SynBST} (h0 : bst.lookup 0 = 0) (btS btO : BDSt) (c t : ℕ) :
    chk2Q bst btS btO c t =
      (effPairListB btS btO [c, t]).all (fun p => bst.lookup p.1 == p.2) := by
  simp only [chk2Q, strictNat_eq, chkSO_eq h0, effPairListB, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, Nat.zero_xor, Nat.xor_zero, Nat.xor_assoc, h0, beq_self_eq_true,
    Bool.true_and, Bool.and_assoc]

def skipListMask (idxs : List ℕ) : ℕ :=
  idxs.foldl (fun acc i => acc ||| (2 ^ i)) 0

private lemma testBit_foldl_skipMask (idxs : List ℕ) (acc0 idx : ℕ) :
    (idxs.foldl (fun acc i => acc ||| (2 ^ i)) acc0).testBit idx =
      (acc0.testBit idx || idxs.elem idx) := by
  induction idxs generalizing acc0 with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.elem_cons,
      Bool.or_assoc]
    congr 1
    by_cases h : idx = i
    · subst h; simp
    · cases hb : (idx == i)
      · simp [Ne.symm h]
      · exact absurd (beq_iff_eq.mp hb) h

private lemma skipListMask_testBit (idxs : List ℕ) (idx : ℕ) :
    (skipListMask idxs).testBit idx = idxs.elem idx := by
  unfold skipListMask
  rw [testBit_foldl_skipMask, Nat.zero_testBit, Bool.false_or]

def fastDpRangeFold (lo hi skipMask : ℕ) (bst : SynBST) :
    List ℕ → ℕ → BDSt → BDSt → Bool
  | [], _, _, _ => true
  | code :: revRest, idx, btS, btO =>
      if idx ≤ lo then true
      else
        let idx' := idx - 1
        let tag := code % 16
        let q1 := (code / 16) % 4096
        let okLoc := hi ≤ idx' || skipMask.testBit idx' ||
          (if tag == 8 then chk2Q bst btS btO q1 (code / 65536) else chk1Q bst btS btO q1)
        if !okLoc then false
        else if tag == 8 then
          let t := code / 65536
          strictBTree (bsetStrict btS.1 8 q1 (bget btS.1 8 q1 ^^^ bget btS.1 8 t)) fun s1 =>
          strictBTree (bsetStrict btS.2 8 t (bget btS.2 8 t ^^^ bget btS.2 8 q1)) fun s2 =>
          strictBTree (bsetStrict btO.1 8 q1 (bget btO.1 8 q1 ^^^ bget btO.1 8 t)) fun o1 =>
          strictBTree (bsetStrict btO.2 8 t (bget btO.2 8 t ^^^ bget btO.2 8 q1)) fun o2 =>
          fastDpRangeFold lo hi skipMask bst revRest idx' (s1, s2) (o1, o2)
        else if tag == 1 || tag == 3 || tag == 11 then
          strictBTree (bsetStrict btS.1 8 q1 (bget btS.2 8 q1)) fun s1 =>
          strictBTree (bsetStrict btS.2 8 q1 (bget btS.1 8 q1)) fun s2 =>
          strictBTree (bsetStrict btO.1 8 q1 (bget btO.2 8 q1)) fun o1 =>
          strictBTree (bsetStrict btO.2 8 q1 (bget btO.1 8 q1)) fun o2 =>
          fastDpRangeFold lo hi skipMask bst revRest idx' (s1, s2) (o1, o2)
        else if tag == 4 || tag == 5 then
          strictBTree (bsetStrict btS.1 8 q1 (bget btS.1 8 q1 ^^^ bget btS.2 8 q1)) fun s1 =>
          strictBTree (bsetStrict btO.1 8 q1 (bget btO.1 8 q1 ^^^ bget btO.2 8 q1)) fun o1 =>
          fastDpRangeFold lo hi skipMask bst revRest idx' (s1, btS.2) (o1, btO.2)
        else
          fastDpRangeFold lo hi skipMask bst revRest idx' btS btO

def fastDpRange (n lo hi : ℕ) (skipIdxs synRows outRows : List ℕ) (bst : SynBST)
    (codes : List ℕ) : Bool :=
  strictSynBST (forceSynBST bst) fun bst' =>
  strictNat (skipListMask skipIdxs) fun sm =>
  strictNat codes.length fun len =>
  strictBDSt (dpInitB n synRows) fun btS0 =>
  strictBDSt (dpInitB n outRows) fun btO0 =>
  bst'.lookup 0 == 0 &&
  fastDpRangeFold lo hi sm bst' codes.reverse len btS0 btO0

def dpStateBack (n : ℕ) (synRows outRows : List ℕ) : List ℕ → BDSt × BDSt
  | [] => (dpInitB n synRows, dpInitB n outRows)
  | code :: rest =>
      let st := dpStateBack n synRows outRows rest
      (dpStepB code st.1, dpStepB code st.2)

private lemma packedChkFHLUTMaskAux_snd (n : ℕ) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (codes : List ℕ) :
    (packedChkFHLUTMaskAux n skipIdxs idx synRows outRows dec codes).2 =
      dpStateBack n synRows outRows codes := by
  induction codes generalizing idx with
  | nil => rfl
  | cons code rest ih =>
    simp only [packedChkFHLUTMaskAux, dpStateBack, ih (idx + 1)]

def dpRangeSpec (lo hi : ℕ) (skipIdxs : List ℕ) (idx n : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | code :: rest =>
      dpRangeSpec lo hi skipIdxs (idx + 1) n synRows outRows dec rest &&
      (if lo ≤ idx && idx < hi then
        skipIdxs.elem idx ||
        (let st := dpStateBack n synRows outRows rest
         (effPairListB st.1 st.2 (codeQubits code)).all (fun p => dec p.1 == p.2))
       else true)

lemma dpRangeSpec_split {lo mid hi : ℕ} (_h1 : lo ≤ mid) (_h2 : mid ≤ hi)
    (skipIdxs : List ℕ) (idx n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (codes : List ℕ)
    (hm1 : dpRangeSpec lo mid skipIdxs idx n synRows outRows dec codes = true)
    (hm2 : dpRangeSpec mid hi skipIdxs idx n synRows outRows dec codes = true) :
    dpRangeSpec lo hi skipIdxs idx n synRows outRows dec codes = true := by
  induction codes generalizing idx with
  | nil => rfl
  | cons code rest ih =>
    simp only [dpRangeSpec, Bool.and_eq_true] at hm1 hm2 ⊢
    refine ⟨ih (idx + 1) hm1.1 hm2.1, ?_⟩
    by_cases hlt : lo ≤ idx ∧ idx < hi
    · rw [if_pos (by simp [hlt])]
      by_cases hmid : idx < mid
      · have hm1' := hm1.2
        rw [if_pos (by simp [hlt.1, hmid])] at hm1'
        exact hm1'
      · have hm2' := hm2.2
        rw [if_pos (by simp [show mid ≤ idx by omega, hlt.2])] at hm2'
        exact hm2'
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact hlt)]

private lemma dpRangeSpec_of_le_lo {lo hi : ℕ} (skipIdxs : List ℕ) (idx n : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (pre suff : List ℕ)
    (hle : idx + pre.length ≤ lo)
    (hsuff : dpRangeSpec lo hi skipIdxs (idx + pre.length) n synRows outRows dec suff = true) :
    dpRangeSpec lo hi skipIdxs idx n synRows outRows dec (pre ++ suff) = true := by
  induction pre generalizing idx with
  | nil => simpa using hsuff
  | cons a rest ih =>
    have hcond : (lo ≤ idx && idx < hi) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le]
      left; simp at hle; omega
    simp only [List.cons_append, dpRangeSpec, hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    exact ih (idx + 1) (by simp at hle ⊢; omega)
      (by simpa [show idx + 1 + rest.length = idx + (a :: rest).length by simp; omega] using hsuff)

private lemma fastDpRangeFold_sound {lo hi : ℕ} (skipIdxs : List ℕ) (n : ℕ)
    (synRows outRows : List ℕ) (bst : SynBST) (h0 : bst.lookup 0 = 0) :
    ∀ (rev suff : List ℕ),
      dpRangeSpec lo hi skipIdxs rev.length n synRows outRows bst.lookup suff = true →
      fastDpRangeFold lo hi (skipListMask skipIdxs) bst rev rev.length
        (dpStateBack n synRows outRows suff).1 (dpStateBack n synRows outRows suff).2 = true →
      dpRangeSpec lo hi skipIdxs 0 n synRows outRows bst.lookup (rev.reverse ++ suff) = true
  | [], suff, hsuff, _ => by simpa using hsuff
  | code :: revRest, suff, hsuff, hfold => by
    unfold fastDpRangeFold at hfold
    by_cases hle : (code :: revRest).length ≤ lo
    · apply dpRangeSpec_of_le_lo skipIdxs 0 n synRows outRows bst.lookup (code :: revRest).reverse suff
      · simp only [Nat.zero_add, List.length_reverse]; exact hle
      · simpa only [Nat.zero_add, List.length_reverse] using hsuff
    · rw [if_neg hle] at hfold
      dsimp only at hfold
      have hsub : (code :: revRest).length - 1 = revRest.length := by simp
      rw [hsub] at hfold
      set btS := (dpStateBack n synRows outRows suff).1
      set btO := (dpStateBack n synRows outRows suff).2
      set okLoc : Bool :=
        decide (hi ≤ revRest.length) || (skipListMask skipIdxs).testBit revRest.length ||
          (if (code % 16 == 8) then chk2Q bst btS btO ((code / 16) % 4096) (code / 65536)
           else chk1Q bst btS btO ((code / 16) % 4096))
      have hok : okLoc = true := by
        by_contra hfalse
        have hfb : okLoc = false := Bool.eq_false_iff.mpr hfalse
        change (if !okLoc then false else _) = true at hfold
        simp [hfb] at hfold
      change (if !okLoc then false else _) = true at hfold
      rw [show (!okLoc) = false by simp [hok], if_neg Bool.false_ne_true] at hfold
      have hsuff' : dpRangeSpec lo hi skipIdxs revRest.length n synRows outRows
          bst.lookup (code :: suff) = true := by
        simp only [dpRangeSpec, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · have hlen1 : revRest.length + 1 = (code :: revRest).length := by simp
          rw [hlen1]
          exact hsuff
        · by_cases hwin : lo ≤ revRest.length ∧ revRest.length < hi
          · rw [if_pos (by simp [hwin])]
            dsimp only [okLoc] at hok
            rw [skipListMask_testBit] at hok
            simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬ (hi ≤ revRest.length) by omega,
              false_or] at hok
            rw [Bool.or_eq_true]
            rcases hok with hskip | heff
            · exact Or.inl hskip
            · right
              by_cases htag : (code % 16 == 8) = true
              · simp only [htag, ↓reduceIte] at heff
                rw [chk2Q_eq h0] at heff
                simpa [codeQubits, htag, btS, btO] using heff
              · have htagf : (code % 16 == 8) = false := Bool.eq_false_iff.mpr htag
                simp only [htagf, Bool.false_eq_true, ↓reduceIte] at heff
                rw [chk1Q_eq h0] at heff
                simpa [codeQubits, htagf, btS, btO] using heff
          · rw [if_neg (by simp only [decide_eq_true_eq]; exact hwin)]
      have hstep : fastDpRangeFold lo hi (skipListMask skipIdxs) bst revRest revRest.length
          (dpStateBack n synRows outRows (code :: suff)).1
          (dpStateBack n synRows outRows (code :: suff)).2 = true := by
        simp only [dpStateBack, dpStepB]
        by_cases h8 : (code % 16 == 8) = true
        · simp only [h8, ↓reduceIte, strictBTree_eq, bsetStrict_eq, bsetS_eq] at hfold ⊢
          exact hfold
        · have h8f : (code % 16 == 8) = false := Bool.eq_false_iff.mpr h8
          simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
          by_cases h1 : (code % 16 == 1 || code % 16 == 3 || code % 16 == 11) = true
          · simp only [h1, ↓reduceIte, strictBTree_eq, bsetStrict_eq, bsetS_eq] at hfold ⊢
            exact hfold
          · have h1f : (code % 16 == 1 || code % 16 == 3 || code % 16 == 11) = false :=
              Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
            by_cases h4 : (code % 16 == 4 || code % 16 == 5) = true
            · simp only [h4, ↓reduceIte, strictBTree_eq, bsetStrict_eq, bsetS_eq] at hfold ⊢
              exact hfold
            · have h4f : (code % 16 == 4 || code % 16 == 5) = false :=
                Bool.eq_false_iff.mpr h4
              simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
              exact hfold
      have ih_res := fastDpRangeFold_sound skipIdxs n synRows outRows bst h0
        revRest (code :: suff) hsuff' hstep
      simpa [List.reverse_cons, List.append_assoc] using ih_res

theorem fastDpRange_sound {n lo hi : ℕ} (skipIdxs synRows outRows : List ℕ) (bst : SynBST)
    (codes : List ℕ)
    (h : fastDpRange n lo hi skipIdxs synRows outRows bst codes = true) :
    dpRangeSpec lo hi skipIdxs 0 n synRows outRows bst.lookup codes = true := by
  unfold fastDpRange at h
  simp only [strictSynBST_eq, forceSynBST_eq, strictNat_eq, strictBDSt_eq,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h0, hfold⟩
  rw [show codes.length = codes.reverse.length from (List.length_reverse).symm] at hfold
  have hres := fastDpRangeFold_sound skipIdxs n synRows outRows bst h0
    codes.reverse [] rfl hfold
  simpa [List.reverse_reverse, List.append_nil] using hres

private lemma dpRangeSpec_to_aux {hi : ℕ} (skipIdxs : List ℕ) (n : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) :
    ∀ (codes : List ℕ) (idx : ℕ),
      idx + codes.length ≤ hi →
      dpRangeSpec 0 hi skipIdxs idx n synRows outRows dec codes = true →
      (packedChkFHLUTMaskAux n skipIdxs idx synRows outRows dec codes).1 = true
  | [], _, _, _ => rfl
  | code :: rest, idx, hle, hspec => by
    simp only [dpRangeSpec, Bool.and_eq_true] at hspec
    have hhi : 0 ≤ idx ∧ idx < hi := ⟨Nat.zero_le idx, by simp at hle; omega⟩
    have ih := dpRangeSpec_to_aux skipIdxs n synRows outRows dec rest (idx + 1)
      (by simp at hle ⊢; omega) hspec.1
    have hloc := hspec.2
    rw [if_pos (by simp [hhi])] at hloc
    simp only [packedChkFHLUTMaskAux, Bool.and_eq_true]
    exact ⟨ih, by simpa [packedChkFHLUTMaskAux_snd] using hloc⟩

theorem dpRangeSpec_to_chkFHLUTMask {hi : ℕ} (skipIdxs : List ℕ) (n : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (codes : List ℕ)
    (hle : codes.length ≤ hi)
    (hspec : dpRangeSpec 0 hi skipIdxs 0 n synRows outRows dec codes = true) :
    (packedChkFHLUTMask n skipIdxs synRows outRows dec codes).1 = true := by
  unfold packedChkFHLUTMask
  exact dpRangeSpec_to_aux skipIdxs n synRows outRows dec codes 0 (by simpa using hle) hspec

end PackedFastOps

end HR
end FTQC
