/-
# Kernel Verification & Born Interference Proof for BB18 Adaptive PBC Branch 0

Certifies (`decide +kernel`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
* Operational `t = 1` fault-tolerance outside the 97-location block-prep mask (`< 496`),
* Shared Window-0 online branch detector soundness (`w0DetsOK`), DP soundness (`w0DpOK`), and post-W0 qubit disjointness (`w0Disjoint`),
* Exact quadrant `(1/4, 1/4, 1/4, 1/4)` ideal distribution on `bb18PBC0IdCirc`,
* Exact `(2 ± √2)/8` (`cos²(π/8)` / `sin²(π/8)`) quadrant Born probabilities on `bb18PBC0Circ`.
-/
import Mathlib
import FTQC.HighRate.PBCFastCheck
import FTQC.HighRate.BB18PBCBranch0Dets1b
import FTQC.HighRate.BB18PBCBranch0Dets2b
import FTQC.HighRate.BB18PBCBranch0W0Dets
import FTQC.HighRate.BB18PBCBranch0DP0
import FTQC.HighRate.BB18PBCBranch0DP1
import FTQC.HighRate.BB18PBCBranch0DP2
import FTQC.HighRate.BB18PBCBranch0DP3
import FTQC.HighRate.BB18PBCBranch0DP4
import FTQC.HighRate.BB18PBCBranch0W0DP0
import FTQC.HighRate.BB18PBCBranch0W0DP1

namespace FTQC
namespace HR

open Q Finset

theorem bb18PBC0_dpOK :
    (chkFHLUTMask 209 bb18PBC0SkipIdxs bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0Circ.locs).1 = true := by
  have h01 := dpRangeSpec_split (lo := 0) (mid := 900) (hi := 1900) (by omega) (by omega)
    bb18PBC0SkipIdxs 0 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit bb18PBC0_dpRange_0 bb18PBC0_dpRange_1
  have h02 := dpRangeSpec_split (lo := 0) (mid := 1900) (hi := 3000) (by omega) (by omega)
    bb18PBC0SkipIdxs 0 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit h01 bb18PBC0_dpRange_2
  have h03 := dpRangeSpec_split (lo := 0) (mid := 3000) (hi := 4200) (by omega) (by omega)
    bb18PBC0SkipIdxs 0 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit h02 bb18PBC0_dpRange_3
  have h04 := dpRangeSpec_split (lo := 0) (mid := 4200) (hi := 5600) (by omega) (by omega)
    bb18PBC0SkipIdxs 0 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit h03 bb18PBC0_dpRange_4
  have hlen : bb18PBC0PackedLit.length ≤ 5600 := by decide +kernel
  have hchk : (packedChkFHLUTMask 209 bb18PBC0SkipIdxs bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup (bb18PBC0Circ.locs.map packOp)).1 = true := by
    rw [bb18PBC0_packed_eq]
    exact dpRangeSpec_to_chkFHLUTMask (hi := 5600) bb18PBC0SkipIdxs 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0PackedLit hlen h04
  exact packedChkFHLUTMask_sound (by decide) bb18PBC0SkipIdxs bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup bb18PBC0Circ.locs hchk

theorem bb18PBC0_bst_zero : bb18PBC0SynBST.lookup 0 = 0 := by decide +kernel

theorem bb18PBC0_w0DpOK :
    (chkFHLUTMask 209 bb18PBC0SkipIdxs bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)]
      bb18PBCW0BST.lookup bb18PBC0Circ.locs).1 = true := by
  have h01 := dpRangeSpec_split (lo := 0) (mid := 2000) (hi := 5600) (by omega) (by omega)
    bb18PBC0SkipIdxs 0 209 bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)] bb18PBCW0BST.lookup
    bb18PBC0PackedLit bb18PBC0_w0DpRange_0 bb18PBC0_w0DpRange_1
  have hlen : bb18PBC0PackedLit.length ≤ 5600 := by decide +kernel
  have hchk : (packedChkFHLUTMask 209 bb18PBC0SkipIdxs bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)]
      bb18PBCW0BST.lookup (bb18PBC0Circ.locs.map packOp)).1 = true := by
    rw [bb18PBC0_packed_eq]
    exact dpRangeSpec_to_chkFHLUTMask (hi := 5600) bb18PBC0SkipIdxs 209 bb18PBCW0SynRows
      [(bb18PBC0OutRows)[1]'(by decide)] bb18PBCW0BST.lookup bb18PBC0PackedLit hlen h01
  exact packedChkFHLUTMask_sound (by decide) bb18PBC0SkipIdxs bb18PBCW0SynRows [(bb18PBC0OutRows)[1]'(by decide)]
    bb18PBCW0BST.lookup bb18PBC0Circ.locs hchk

theorem bb18PBC0_w0Disjoint :
    ((bb18PBC0Circ.locs.drop bb18PBCW0LocLen).all fun op =>
      op.qubits.all fun q => decide (q ∉ bb18PBCW0ReadSlots)) = true :=
  packedW0Disjoint_sound (by decide) bb18PBCW0LocLen bb18PBCW0ReadSlots bb18PBC0Circ.locs
    bb18PBC0_packed_eq (by decide +kernel)

theorem bb18PBC0_skip_lt : bb18PBC0SkipIdxs.all (fun k => k < 496) = true := by
  decide

theorem bb18PBC0_head_eq :
    ∃ rest : List (OpH 209),
      bb18PBC0Circ.locs = .prepT ⟨9, by omega⟩ :: rest ∧
      bb18PBC0IdCirc.locs = .prepZ ⟨9, by omega⟩ :: rest :=
  packedHead_eq (by decide) bb18PBC0Circ.locs bb18PBC0IdCirc.locs
    bb18PBC0_packed_eq bb18PBC0Id_packed_eq ⟨9, by omega⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bb18PBC0Id_quarters :
    idealDistH bb18PBC0IdCirc bb18PBC0Dec (toPat 4 0) = (1 / 4 : ℝ) ∧
      idealDistH bb18PBC0IdCirc bb18PBC0Dec (toPat 4 1) = (1 / 4 : ℝ) ∧
      idealDistH bb18PBC0IdCirc bb18PBC0Dec (toPat 4 2) = (1 / 4 : ℝ) ∧
      idealDistH bb18PBC0IdCirc bb18PBC0Dec (toPat 4 3) = (1 / 4 : ℝ) := by
  have hno1 : noPrepT bb18PBC0IdCirc.locs 512 = true :=
    prepTMask_and_zero_noPrepT _ _ (by rw [← packedPrepTMask_eq (by decide), bb18PBC0Id_packed_eq]; decide +kernel)
  have hno2 : noPrepT bb18PBC0IdCirc.locs 33280 = true :=
    prepTMask_and_zero_noPrepT _ _ (by rw [← packedPrepTMask_eq (by decide), bb18PBC0Id_packed_eq]; decide +kernel)
  have hsym1 : (let r := iterNH bb18PBC0IdCirc.locs (0, 512, 0)
      detBitsN 209 bb18PBC0SynRows r.1 == 0 && detBitsN 209 bb18PBC0OutRows r.1 == 1) = true := by
    dsimp only
    rw [← packedIterNH_eq (by decide) bb18PBC0IdCirc.locs (0, 512, 0), bb18PBC0Id_packed_eq,
      ← fastDetBitsN_eq, ← fastDetBitsN_eq]
    decide +kernel
  have hsym2 : (let r := iterNH bb18PBC0IdCirc.locs (0, 33280, 0)
      detBitsN 209 bb18PBC0SynRows r.1 == 0 && detBitsN 209 bb18PBC0OutRows r.1 == 2) = true := by
    dsimp only
    rw [← packedIterNH_eq (by decide) bb18PBC0IdCirc.locs (0, 33280, 0), bb18PBC0Id_packed_eq,
      ← fastDetBitsN_eq, ← fastDetBitsN_eq]
    decide +kernel
  exact born_quadrant_quarters bb18PBC0IdCirc bb18PBC0Id_cxok bb18PBC0Id_ord bb18PBC0SynRows bb18PBC0OutRows
    bb18PBC0SynCerts bb18PBC0Fixed23Certs bb18PBC0SynBST.lookup bb18PBC0Id_detsOK bb18PBC0_bst_zero (by decide)
    bb18PBC0Id_fixed23OK 512 33280 hno1 hno2 hsym1 hsym2

theorem bb18PBC0_ideal_quadrants :
    let p_plus : ℝ := (2 + Real.sqrt 2) / 8
    let p_minus : ℝ := (2 - Real.sqrt 2) / 8
    idealDistH bb18PBC0Circ bb18PBC0Dec (toPat 4 0) = p_plus ∧
      idealDistH bb18PBC0Circ bb18PBC0Dec (toPat 4 1) = p_minus ∧
      idealDistH bb18PBC0Circ bb18PBC0Dec (toPat 4 2) = (if true then p_minus else p_plus) ∧
      idealDistH bb18PBC0Circ bb18PBC0Dec (toPat 4 3) = (if true then p_plus else p_minus) := by
  obtain ⟨rest, hC, hId⟩ := bb18PBC0_head_eq
  obtain ⟨hq0, hq1, hq2, hq3⟩ := bb18PBC0Id_quarters
  have hiter : iterNH bb18PBC0IdCirc.locs (2 ^ 9, 2596148429342971677991162622354000, 0) = (0, 329710850518094922367575233770192902, 3) := by
    rw [← packedIterNH_eq (by decide) bb18PBC0IdCirc.locs (2 ^ 9, 2596148429342971677991162622354000, 0), bb18PBC0Id_packed_eq]
    decide +kernel
  have hbx_eq : (xorRowsMask (bb18PBC0SynRows ++ bb18PBC0OutRows.drop 2) 1628355812906309040548655076832238060443678015509 ^^^ 1450083655789255241532063420388621408495839739904) = 329710850518094922367575233770192902 := by
    decide +kernel
  have hre : (ω8 * iPow (3 : Fin 4)).re = 1 / Real.sqrt 2 := re_w8_mul_iPow3
  have hnz : ‖ω8 * iPow (3 : Fin 4)‖ = 1 := norm_w8_mul_iPow3
  have hbx_agree : ∀ r : Pat 209, irunFinalH bb18PBC0IdCirc r () ≠ 0 →
      dot (toPat 209 329710850518094922367575233770192902) r =
        if true then
          bb18PBC0Dec r ⟨0, by decide⟩ + bb18PBC0Dec r ⟨1, by decide⟩
        else
          bb18PBC0Dec r ⟨0, by decide⟩ := by
    intro r hir
    have hsyn0 : detBits bb18PBC0SynRows r = 0 :=
      detsOKH_zero_on_support bb18PBC0IdCirc bb18PBC0Id_cxok bb18PBC0SynRows bb18PBC0SynCerts bb18PBC0Id_detsOK r hir
    have hspec0 : detBits (bb18PBC0OutRows.drop 2) r = 0 :=
      detsOKH_zero_on_support bb18PBC0IdCirc bb18PBC0Id_cxok (bb18PBC0OutRows.drop 2) bb18PBC0Fixed23Certs bb18PBC0Id_fixed23OK r hir
    have hall0 : detBits (bb18PBC0SynRows ++ bb18PBC0OutRows.drop 2) r = 0 :=
      detBits_append_eq_zero bb18PBC0SynRows (bb18PBC0OutRows.drop 2) r hsyn0 hspec0
    have hxor0 : dot (toPat 209 (xorRowsMask (bb18PBC0SynRows ++ bb18PBC0OutRows.drop 2) 1628355812906309040548655076832238060443678015509)) r = 0 :=
      dot_xorRowsMask_eq_zero (bb18PBC0SynRows ++ bb18PBC0OutRows.drop 2) r hall0 1628355812906309040548655076832238060443678015509
    have hdot_eq : dot (toPat 209 329710850518094922367575233770192902) r = dot (toPat 209 1450083655789255241532063420388621408495839739904) r := by
      rw [← hbx_eq, toPat_xor, dot_add_left, hxor0, zero_add]
    rw [hdot_eq]
    have hdec0 : bb18PBC0Dec r ⟨0, by decide⟩ = dot (toPat 209 (bb18PBC0OutRows.getD 0 0)) r := by
      unfold bb18PBC0Dec linearDec
      rw [hsyn0, bb18PBC0_bst_zero, Nat.xor_zero]
      have htb0 := toPat_testBit_detBits bb18PBC0OutRows r 0 (by decide)
      change toPat bb18PBC0OutRows.length (detBits bb18PBC0OutRows r) ⟨0, by decide⟩ = _
      rw [htb0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide), Option.getD_some]
      rcases z2_cases (dot (toPat 209 (bb18PBC0OutRows[0]' (by decide))) r) with h | h <;> simp [h]
    have hdec1 : bb18PBC0Dec r ⟨1, by decide⟩ = dot (toPat 209 (bb18PBC0OutRows.getD 1 0)) r := by
      unfold bb18PBC0Dec linearDec
      rw [hsyn0, bb18PBC0_bst_zero, Nat.xor_zero]
      have htb1 := toPat_testBit_detBits bb18PBC0OutRows r 1 (by decide)
      change toPat bb18PBC0OutRows.length (detBits bb18PBC0OutRows r) ⟨1, by decide⟩ = _
      rw [htb1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide), Option.getD_some]
      rcases z2_cases (dot (toPat 209 (bb18PBC0OutRows[1]' (by decide))) r) with h | h <;> simp [h]
    rw [hdec0, hdec1]
    have hmask : (if true then (bb18PBC0OutRows.getD 0 0 ^^^ bb18PBC0OutRows.getD 1 0) else bb18PBC0OutRows.getD 0 0) =
        1450083655789255241532063420388621408495839739904 := by decide
    simp only [↓reduceIte] at hmask ⊢; rw [← hmask, toPat_xor, dot_add_left]
  exact born_quadrant_cos_pi_8_pos bb18PBC0Circ bb18PBC0IdCirc bb18PBC0Id_cxok ⟨9, by omega⟩ rest hC hId
    bb18PBC0Id_noPrepT_all bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup (by decide) hq0 hq1 hq2 hq3
    2596148429342971677991162622354000 329710850518094922367575233770192902 (3 : Fin 4) hiter hre hnz true hbx_agree

theorem bb18PBC0_D_nontrivial :
    bb18PBC0Dec 0 ≠ bb18PBC0Dec (toPat 209 20440866004238062825048662605824) := by
  intro h
  have h0 := congrFun h 0
  revert h0
  unfold bb18PBC0Dec linearDec
  rw [detBits_zero, detBits_zero, bb18PBC0_bst_zero, Nat.xor_zero, detBits_toPat, detBits_toPat,
    ← fastDetBitsN_eq, ← fastDetBitsN_eq]
  simp only [toPat_apply]
  decide +kernel

theorem bb18PBC0_badPair_ok :
    checkBadPairWitness 209 bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynBST.lookup 2
      bb18PBC0Circ.locs 496 0 134217728 774 1 0 = true :=
  fastCheckBadPairWitness_sound (by decide) _ _ _ _ _ _ _ _ _ _ _
    (by rw [bb18PBC0_packed_eq]; decide +kernel)

theorem bb18PBC0_nonvacuous (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (adv : AdversaryH bb18PBC0Circ Unit) (env0 : Finset (LocH bb18PBC0Circ) → Unit → ℂ),
      adv.Valid ∧ EnvNormalizedH env0 ∧
        0 < tvDist (outDistH bb18PBC0Circ (Q.bern p) adv env0 bb18PBC0Dec)
          (idealDistH bb18PBC0Circ bb18PBC0Dec) :=
  tvDist_pos_of_bad_pair bb18PBC0Circ bb18PBC0_cxok bb18PBC0_ord
    bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynCerts bb18PBC0Fixed23Certs bb18PBC0SynBST.lookup 2 bb18PBC0_detsOK bb18PBC0_bst_zero
    bb18PBC0_fixed23OK 496 0 134217728 774 1 0 bb18PBC0_badPair_ok p hp0 hp1

end HR
end FTQC
