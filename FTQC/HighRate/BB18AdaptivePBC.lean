/-
# Single-Block BB18 (`[[18, 4, 4]]`) Adaptive Clifford+T PBC Theorem (Theorem A)

Machine-checks end-to-end fault-tolerant adaptive Clifford+`T` Pauli-based computation inside a
single `[[18, 4, 4]]` bivariate-bicycle code block (`n = 209`, `peakLiveQubits = 32 ≤ 40`):
1. **Window 0 (causal measurement):** measures `Z_L,3 Z_L,0` (weight `4`, 3 repetitions separated
   by a buffer 7-check Z-stabilizer round `z0b`) and `X_L,0`, completing strictly before tick `135`
   (location `3046`).
2. **Causal branch decision (`bb18W0BranchDec`):** reads solely `bb18PBCW0ReadSlots`, verified
   causally retired before `bb18PBCW0Tick` on both branch circuits (`bb18AdaptiveProto_causal0`,
   `bb18AdaptiveProto_causal1`) and disjoint from all operations at locations `≥ 3046`.
3. **Window 1 (adaptive `+Y_L,3` vs `X_L,3`) & Window 2 (readout):**
   * **Adaptive Born interference (`bb18AdaptivePBC_ideal_cos_sq_pi_8`):** `(2 + √2)/4 = cos²(π/8)`,
     strictly outperforming the non-adaptive marginalized success probability `1/2` (`bb18NonAdaptive_born_half`).
   * **Quantum causal no-signaling & exact quadratic TV suppression (`bb18AdaptivePBC_tv_bound`):**
     for any valid causal correlated adversary and operational local-stochastic noise law `P`
     outside the `97`-location block-prep mask (`< 496`),
     `tvDist p_marg bb18AdaptiveIdealDist ≤ (5431.choose 2 : ℝ) * p^2 = 14745165 * p^2`,
     and `≤ 1135 * p_dist^2 + 14745165 * p^2` with `[[15, 1, 3]]` magic-state distillation
     (`bb18AdaptivePBC_with_rm15_distill_bound`).
   * **Non-vacuity (`bb18AdaptivePBC_nonvacuous`):** concrete single-qubit Bernoulli noise admits
     adversaries with strictly positive `tvDist`.
-/
import Mathlib
import FTQC.HighRate.Adaptive
import FTQC.HighRate.WindowedCluster
import FTQC.HighRate.PBCHelpers
import FTQC.HighRate.BB18PBCBranch0
import FTQC.HighRate.BB18PBCBranch1
import FTQC.HighRate.RM15Distill
import FTQC.HighRate.SingleCodePBC

namespace FTQC
namespace HR

open Q Finset

/-! ## Causal Adaptive Protocol Specification & Prefix Equivalence -/

/-- The 1-adaptive (`W = 1`, Boolean branch) single-block `[[18, 4, 4]]` Clifford+`T` PBC protocol. -/
def bb18AdaptiveProto : AdaptiveProtocol 209 1 Bool where
  winTick := fun _ => bb18PBCW0Tick
  winReadSlots := fun _ => bb18PBCW0ReadSlots
  branchCirc := fun b => if b 0 then bb18PBC1Circ else bb18PBC0Circ
  extractBranch := fun r _ => bb18W0BranchDec r

theorem bb18AdaptiveProto_causal0 : bb18AdaptiveProto.Causal bb18PBC0Circ :=
  (AdaptiveProtocol.causalOK_iff bb18AdaptiveProto bb18PBC0Circ).mp (by decide +kernel)

theorem bb18AdaptiveProto_causal1 : bb18AdaptiveProto.Causal bb18PBC1Circ :=
  (AdaptiveProtocol.causalOK_iff bb18AdaptiveProto bb18PBC1Circ).mp (by decide +kernel)

theorem bb18Adaptive_prefix_eq :
    bb18PBC0Circ.locs.take bb18PBCW0LocLen = bb18PBC1Circ.locs.take bb18PBCW0LocLen :=
  packedPrefix_eq (by decide) bb18PBC0Circ.locs bb18PBC1Circ.locs
    bb18PBC0_packed_eq bb18PBC1_packed_eq bb18PBCW0LocLen (by decide +kernel)

theorem bb18Adaptive_peakLive (b : Fin 1 → Bool) :
    (bb18AdaptiveProto.branchCirc b).peakLiveQubits ≤ 40 := by
  dsimp only [bb18AdaptiveProto]
  cases b 0
  · exact bb18PBC0_peakLive
  · exact bb18PBC1_peakLive

lemma bb18PBC0_locs_len : bb18PBC0Circ.locs.length = 5528 := by
  have h1 := congrArg List.length bb18PBC0_packed_eq
  rw [List.length_map] at h1
  exact h1.trans (by decide +kernel)

lemma bb18PBC1_locs_len : bb18PBC1Circ.locs.length = 4925 := by
  have h1 := congrArg List.length bb18PBC1_packed_eq
  rw [List.length_map] at h1
  exact h1.trans (by decide +kernel)

lemma bb18PBC1_locs_le_0 : bb18PBC1Circ.locs.length ≤ bb18PBC0Circ.locs.length := by
  rw [bb18PBC0_locs_len, bb18PBC1_locs_len]
  decide

lemma bb18PBC_w0Len_le :
    bb18PBCW0LocLen ≤ bb18PBC0Circ.locs.length ∧ bb18PBCW0LocLen ≤ bb18PBC1Circ.locs.length := by
  rw [bb18PBC0_locs_len, bb18PBC1_locs_len]
  decide

/-! ## Ideal Adaptive Born `cos²(π/8)` vs Non-Adaptive `1/2` -/

/-- Joint `(branch, outputBit0)` ideal Born distribution of the adaptive BB18 Clifford+`T` protocol. -/
noncomputable def bb18AdaptiveIdealJoint : (Fin 1 → Bool) × ZMod 2 → ℝ := fun (b, y) =>
  if b 0 then
    idealDistH bb18PBC1Circ bb18PBC1Dec (toPat 4 ((if y = 1 then 1 else 0) + 2))
  else
    idealDistH bb18PBC0Circ bb18PBC0Dec (toPat 4 (if y = 1 then 1 else 0))

/-- Marginalized ideal output Born distribution on bit `0` of the adaptive BB18 PBC protocol. -/
noncomputable def bb18AdaptiveIdealDist : ZMod 2 → ℝ := fun y =>
  ∑ b : Fin 1 → Bool, bb18AdaptiveIdealJoint (b, y)

lemma bb18AdaptiveIdealJoint_nonneg (x : (Fin 1 → Bool) × ZMod 2) :
    0 ≤ bb18AdaptiveIdealJoint x := by
  rcases x with ⟨b, y⟩
  dsimp only [bb18AdaptiveIdealJoint]
  cases hb : b 0
  · rw [if_neg Bool.false_ne_true]
    exact idealDistH_nonneg bb18PBC0Circ bb18PBC0Dec _
  · rw [if_pos rfl]
    exact idealDistH_nonneg bb18PBC1Circ bb18PBC1Dec _

lemma bb18AdaptiveIdealJoint_vals :
    bb18AdaptiveIdealJoint (fun _ => false, 0) = (2 + Real.sqrt 2) / 8 ∧
    bb18AdaptiveIdealJoint (fun _ => false, 1) = (2 - Real.sqrt 2) / 8 ∧
    bb18AdaptiveIdealJoint (fun _ => true, 0) = (2 + Real.sqrt 2) / 8 ∧
    bb18AdaptiveIdealJoint (fun _ => true, 1) = (2 - Real.sqrt 2) / 8 := by
  have h0 := bb18PBC0_ideal_quadrants
  have h1 := bb18PBC1_ideal_quadrants
  dsimp only at h0 h1
  rcases h0 with ⟨h00, h01, h02, h03⟩
  rcases h1 with ⟨h10, h11, h12, h13⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at h12 h13
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [bb18AdaptiveIdealJoint]
    rw [if_neg Bool.false_ne_true, if_neg zero_ne_one]
    exact h00
  · dsimp only [bb18AdaptiveIdealJoint]
    rw [if_neg Bool.false_ne_true, if_pos rfl]
    exact h01
  · dsimp only [bb18AdaptiveIdealJoint]
    rw [if_pos rfl, if_neg zero_ne_one, zero_add]
    exact h12
  · dsimp only [bb18AdaptiveIdealJoint]
    rw [if_pos rfl, if_pos rfl]
    exact h13

private lemma fin1_bool_eq_cases (b : Fin 1 → Bool) :
    b = (fun _ => false) ∨ b = (fun _ => true) := by
  by_cases h : b 0
  · right; funext i; exact (Fin.fin_one_eq_zero i) ▸ h
  · left; funext i; exact (Fin.fin_one_eq_zero i) ▸ Bool.eq_false_iff.mpr h

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ b : Fin 1 → Bool, f b) = f (fun _ => false) + f (fun _ => true) := by
  let S : Finset (Fin 1 → Bool) := {fun _ => false, fun _ => true}
  have hS : S = Finset.univ := by
    ext b
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact fin1_bool_eq_cases b
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h; have := congrFun h 0; simp at this
  rw [← hS]
  simp only [S, Finset.sum_insert (Finset.mem_singleton.not.mpr hne), Finset.sum_singleton]

lemma bb18AdaptiveIdealJoint_sum_one :
    ∑ x : (Fin 1 → Bool) × ZMod 2, bb18AdaptiveIdealJoint x = 1 := by
  rw [Fintype.sum_prod_type]
  rw [sum_fin1_bool]
  have hsum_z2 : ∀ f : ZMod 2 → ℝ, (∑ y : ZMod 2, f y) = f 0 + f 1 := fun f => by
    have hz : ({0, 1} : Finset (ZMod 2)) = Finset.univ := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [← hz, Finset.sum_insert (Finset.mem_singleton.not.mpr h01), Finset.sum_singleton]
  rw [hsum_z2, hsum_z2]
  have hvals := bb18AdaptiveIdealJoint_vals
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
  ring

private lemma cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  rw [Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  ring

/-- **Theorem A1 (Adaptive Born Interference):** the online adaptive BB18 Clifford+`T` PBC protocol
achieves ideal target outcome probabilities `(2 + √2)/4 = cos²(π/8)` at outcome `0` and
`(2 - √2)/4 = sin²(π/8)` at outcome `1`. -/
theorem bb18AdaptivePBC_ideal_cos_sq_pi_8 :
    bb18AdaptiveIdealDist 0 = (2 + Real.sqrt 2) / 4 ∧
      bb18AdaptiveIdealDist 0 = Real.cos (Real.pi / 8) ^ 2 ∧
      bb18AdaptiveIdealDist 1 = (2 - Real.sqrt 2) / 4 := by
  have hvals := bb18AdaptiveIdealJoint_vals
  have h0 : bb18AdaptiveIdealDist 0 = (2 + Real.sqrt 2) / 4 := by
    unfold bb18AdaptiveIdealDist
    rw [sum_fin1_bool, hvals.1, hvals.2.2.1]
    ring
  have h1 : bb18AdaptiveIdealDist 1 = (2 - Real.sqrt 2) / 4 := by
    unfold bb18AdaptiveIdealDist
    rw [sum_fin1_bool, hvals.2.1, hvals.2.2.2]
    ring
  exact ⟨h0, h0.trans cos_pi_div_eight_sq.symm, h1⟩

/-- **Non-Adaptive Baseline (`1/2`):** marginalizing output bit `0` of Branch 0 without causal
branch switching yields exact uniform `1/2`, strictly inferior to `cos²(π/8) ≈ 0.8536`. -/
theorem bb18NonAdaptive_born_half :
    (∑ o ∈ Finset.univ.filter (fun o : Pat 4 => o ⟨0, by decide⟩ = 0),
      idealDistH bb18PBC0Circ bb18PBC0Dec o) = (1 / 2 : ℝ) := by
  have h0 := bb18PBC0_ideal_quadrants
  dsimp only at h0
  rcases h0 with ⟨hq0, hq1, hq2, hq3⟩
  simp only [↓reduceIte] at hq2 hq3
  have htot := idealDistH_sum_one bb18PBC0Circ bb18PBC0_cxok bb18PBC0Dec
  have hf_nn : ∀ x : Pat 4, 0 ≤ idealDistH bb18PBC0Circ bb18PBC0Dec x :=
    idealDistH_nonneg bb18PBC0Circ bb18PBC0Dec
  generalize idealDistH bb18PBC0Circ bb18PBC0Dec = f at htot hq0 hq1 hq2 hq3 hf_nn ⊢
  let S4 : Finset (Pat 4) := {toPat 4 0, toPat 4 1, toPat 4 2, toPat 4 3}
  have h01 : toPat 4 0 ≠ toPat 4 1 := by
    intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
  have h02 : toPat 4 0 ≠ toPat 4 2 := by
    intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
  have h03 : toPat 4 0 ≠ toPat 4 3 := by
    intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
  have h12 : toPat 4 1 ≠ toPat 4 2 := by
    intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
  have h13 : toPat 4 1 ≠ toPat 4 3 := by
    intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
  have h23 : toPat 4 2 ≠ toPat 4 3 := by
    intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
  have hS4_sum : ∑ o ∈ S4, f o = 1 := by
    simp only [S4]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h23),
      Finset.sum_singleton, hq0, hq1, hq2, hq3]
    ring
  have hzero_out : ∀ o : Pat 4, o ∉ S4 → f o = 0 := by
    have hsplit : ∑ o ∈ Finset.univ \ S4, f o + ∑ o ∈ S4, f o = ∑ o : Pat 4, f o :=
      Finset.sum_sdiff (Finset.subset_univ S4)
    have hrest0 : ∑ o ∈ Finset.univ \ S4, f o = 0 := by
      linarith
    intro o ho
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hf_nn x)).mp
      hrest0 o (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ho⟩)
  let T : Finset (Pat 4) := Finset.univ.filter (fun o : Pat 4 => o ⟨0, by decide⟩ = 0)
  have hp0 : toPat 4 0 ∈ T := by simp [T]
  have hp2 : toPat 4 2 ∈ T := by simp [T, toPat]
  have hp1 : toPat 4 1 ∉ T := by simp [T, toPat]
  have hp3 : toPat 4 3 ∉ T := by simp [T, toPat]
  have hsub_eq : ∑ o ∈ T, f o = ∑ o ∈ ({toPat 4 0, toPat 4 2} : Finset (Pat 4)), f o := by
    symm
    apply Finset.sum_subset
    · intro o ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl <;> assumption
    · intro o _ hoN
      apply hzero_out
      intro hoS4
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hoS4
      rcases hoS4 with rfl | rfl | rfl | rfl
      · exact hoN (Finset.mem_insert_self _ _)
      · exact hp1 ‹_›
      · exact hoN (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact hp3 ‹_›
  rw [hsub_eq, Finset.sum_insert (Finset.mem_singleton.not.mpr h02), Finset.sum_singleton, hq0, hq2]
  ring

/-! ## Quantum Causal No-Signaling & End-to-End Adaptive TV Bound -/

private lemma finCast_inj {m n : ℕ} (hle : m ≤ n) {a b : Fin m}
    (h : (⟨a.val, lt_of_lt_of_le a.isLt hle⟩ : Fin n) = ⟨b.val, lt_of_lt_of_le b.isLt hle⟩) :
    a = b :=
  Fin.ext (Fin.mk.inj h)

private lemma finCast_val {m n : ℕ} (hle : m ≤ n) (ℓ : Fin m) :
    (⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hle⟩ : Fin n).val = ℓ.val := rfl

/-- Embedding from Branch 1 locations into the common `5528`-location fault index space. -/
noncomputable def bb18Embed1 (ℓ : LocH bb18PBC1Circ) : LocH bb18PBC0Circ :=
  ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt bb18PBC1_locs_le_0⟩

lemma bb18Embed1_inj : Function.Injective bb18Embed1 :=
  fun _ _ h => finCast_inj bb18PBC1_locs_le_0 h

/-- Restriction of a global fault set `F : Finset (LocH bb18PBC0Circ)` to Branch 1. -/
noncomputable def bb18RestrictF1 (F : Finset (LocH bb18PBC0Circ)) : Finset (LocH bb18PBC1Circ) :=
  Finset.univ.filter fun ℓ => bb18Embed1 ℓ ∈ F

/-- Operational locations on Branch 0 excluding the `97`-location block-prep mask (`< 496`). -/
noncomputable def bb18OpLocs : Finset (LocH bb18PBC0Circ) :=
  Finset.univ.filter fun ℓ => ℓ.val ∉ bb18PBC0SkipIdxs

private def skipFin5528 : List (Fin 5528) :=
  bb18PBC0SkipIdxs.map fun k => ⟨k % 5528, Nat.mod_lt k (by decide)⟩

private lemma fin_filter_card_le {m L K : ℕ} (hm : m = L) (skip : List ℕ)
    (h : (Finset.univ.filter fun ℓ : Fin L => ℓ.val ∉ skip).card ≤ K) :
    (Finset.univ.filter fun ℓ : Fin m => ℓ.val ∉ skip).card ≤ K := by
  subst hm
  exact h

lemma bb18OpLocs_card : bb18OpLocs.card ≤ 5431 := by
  have hnd : skipFin5528.Nodup := by decide +kernel
  have hlen : skipFin5528.length = 97 := by decide +kernel
  have hlt : bb18PBC0SkipIdxs.all (· < 5528) = true := by decide +kernel
  let S : Finset (Fin 5528) := ⟨Multiset.ofList skipFin5528, hnd⟩
  have hScard : S.card = 97 := hlen
  let A : Finset (Fin 5528) := Finset.univ.filter fun ℓ : Fin 5528 => ℓ.val ∉ bb18PBC0SkipIdxs
  have hdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro ℓ hA hS
    have hnot : ℓ.val ∉ bb18PBC0SkipIdxs := (Finset.mem_filter.mp hA).2
    have hmemList : ℓ ∈ skipFin5528 := hS
    rcases List.mem_map.mp hmemList with ⟨k, hk_mem, hk_eq⟩
    have hk_lt : k < 5528 := of_decide_eq_true (List.all_eq_true.mp hlt k hk_mem)
    have hval : ℓ.val = k := by
      have hv := congrArg Fin.val hk_eq
      dsimp at hv
      rw [Nat.mod_eq_of_lt hk_lt] at hv
      exact hv.symm
    exact hnot (hval ▸ hk_mem)
  have hle : A.card + S.card ≤ 5528 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin 5528).le
  have hAcard : A.card ≤ 5431 := by omega
  exact fin_filter_card_le bb18PBC0_locs_len bb18PBC0SkipIdxs hAcard

lemma bb18OpLocs_choose2 : bb18OpLocs.card.choose 2 ≤ 14745165 := by
  have h1 := Nat.choose_le_choose 2 bb18OpLocs_card
  have h2 : (5431 : ℕ).choose 2 = 14745165 := by decide +kernel
  omega

/-- A causal pair of valid adversaries sharing identical local fault operators on Window-0 locations
`< bb18PBCW0LocLen` whenever fault sets agree on `< bb18PBCW0LocLen`. -/
structure BB18CausalAdversary (E : Type*) [Fintype E] where
  adv0 : AdversaryH bb18PBC0Circ E
  adv1 : AdversaryH bb18PBC1Circ E
  valid0 : adv0.Valid
  valid1 : adv1.Valid
  hprefix : ∀ (F : Finset (LocH bb18PBC0Circ)) (k : ℕ) (hk : k < bb18PBCW0LocLen),
    adv0 F ⟨k, lt_of_lt_of_le hk bb18PBC_w0Len_le.1⟩ =
      adv1 (bb18RestrictF1 F) ⟨k, lt_of_lt_of_le hk bb18PBC_w0Len_le.2⟩

/-- Conditional joint `(branch, bit0)` output law under causal execution with fault set `F`. -/
noncomputable def bb18AdaptiveCond {E : Type*} [Fintype E]
    (adv : BB18CausalAdversary E) (env0 : Finset (LocH bb18PBC0Circ) → E → ℂ)
    (F : Finset (LocH bb18PBC0Circ)) : (Fin 1 → Bool) × ZMod 2 → ℝ := fun (b, y) =>
  if b 0 then
    ∑ r : Pat 209,
      if bb18W0BranchDec r = true ∧ bb18PBC1Dec r 0 = y
      then recProbH bb18PBC1Circ adv.adv1 (bb18RestrictF1 F) (env0 F) r else 0
  else
    ∑ r : Pat 209,
      if bb18W0BranchDec r = false ∧ bb18PBC0Dec r 0 = y
      then recProbH bb18PBC0Circ adv.adv0 F (env0 F) r else 0

lemma bb18W0BranchDec_depends_on_readSlots :
    ∀ x y : Pat 209, (∀ q ∈ bb18PBCW0ReadSlots, x q = y q) →
      bb18W0BranchDec x = bb18W0BranchDec y := by
  intro x y hxy
  unfold bb18W0BranchDec linearDec
  have hsyn : detBits bb18PBCW0SynRows x = detBits bb18PBCW0SynRows y := by
    apply detBits_congr
    intro w hw
    apply dot_congr_mem x y
    intro q hq
    apply hxy q
    have hall : bb18PBCW0SynRows.all (fun r =>
        (List.finRange 209).all fun i => !(r.testBit i.val) || decide (i ∈ bb18PBCW0ReadSlots)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    have hm := hall w hw
    rw [List.all_eq_true] at hm
    have hq' := hm q (List.mem_finRange q)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq'
    rcases hq' with hzero | hmem
    · simp [toPat, hzero] at hq
    · exact hmem
  have hout : detBits [bb18PBC0OutRows[1]'(by decide)] x =
      detBits [bb18PBC0OutRows[1]'(by decide)] y := by
    apply detBits_congr
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    apply dot_congr_mem x y
    intro q hq
    apply hxy q
    have hall : ((List.finRange 209).all fun i =>
        !((bb18PBC0OutRows[1]'(by decide)).testBit i.val) || decide (i ∈ bb18PBCW0ReadSlots)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    have hq' := hall q (List.mem_finRange q)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq'
    rcases hq' with hzero | hmem
    · simp [toPat, hzero] at hq
    · exact hmem
  rw [hsyn, hout]
where
  dot_congr_mem (x y : Pat 209) {w : ℕ}
      (h : ∀ q : Fin 209, toPat 209 w q ≠ 0 → x q = y q) :
      dot (toPat 209 w) x = dot (toPat 209 w) y := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : toPat 209 w i = 0
    · simp [hi]
    · rw [h i hi]

private lemma w0Disjoint_prop_of {n L₀ : ℕ} (slots : List (Fin n)) (L : List (OpH n))
    (hd : ((L.drop L₀).all fun op => op.qubits.all fun q => decide (q ∉ slots)) = true) :
    ∀ k (hk : k < L.length), L₀ ≤ k →
      ∀ q ∈ (L.get ⟨k, hk⟩).qubits, q ∉ slots := by
  rw [List.all_eq_true] at hd
  intro k hk hle q hq
  have hk' : k - L₀ < (L.drop L₀).length := by simp; omega
  have heq : (L.drop L₀)[k - L₀] = L[k] := by
    simp [List.getElem_drop, show L₀ + (k - L₀) = k by omega]
  have hm := hd L[k] (heq ▸ List.getElem_mem hk')
  rw [List.all_eq_true] at hm
  exact decide_eq_true_eq.mp (hm q (by simpa [List.get_eq_getElem] using hq))

lemma bb18PBC0_w0Disjoint_prop :
    ∀ k (hk : k < bb18PBC0Circ.locs.length), bb18PBCW0LocLen ≤ k →
      ∀ q ∈ (bb18PBC0Circ.locs.get ⟨k, hk⟩).qubits, q ∉ bb18PBCW0ReadSlots :=
  w0Disjoint_prop_of bb18PBCW0ReadSlots bb18PBC0Circ.locs bb18PBC0_w0Disjoint

lemma bb18PBC1_w0Disjoint_prop :
    ∀ k (hk : k < bb18PBC1Circ.locs.length), bb18PBCW0LocLen ≤ k →
      ∀ q ∈ (bb18PBC1Circ.locs.get ⟨k, hk⟩).qubits, q ∉ bb18PBCW0ReadSlots :=
  w0Disjoint_prop_of bb18PBCW0ReadSlots bb18PBC1Circ.locs bb18PBC1_w0Disjoint

private lemma recProbH_nonneg_gen {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (adv : AdversaryH C E) (F : Finset (LocH C)) (env : E → ℂ) (r : Pat n) :
    0 ≤ recProbH C adv F env r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bb18AdaptiveCond_nonneg {E : Type*} [Fintype E]
    (adv : BB18CausalAdversary E) (env0 : Finset (LocH bb18PBC0Circ) → E → ℂ)
    (F : Finset (LocH bb18PBC0Circ)) (x : (Fin 1 → Bool) × ZMod 2) :
    0 ≤ bb18AdaptiveCond adv env0 F x := by
  rcases x with ⟨b, y⟩
  dsimp only [bb18AdaptiveCond]
  cases hb : b 0
  · rw [if_neg Bool.false_ne_true]
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact recProbH_nonneg_gen _ _ _ _ _
    · rfl
  · rw [if_pos rfl]
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact recProbH_nonneg_gen _ _ _ _ _
    · rfl

lemma bb18AdaptiveCond_sum_one {E : Type*} [Fintype E]
    (adv : BB18CausalAdversary E) (env0 : Finset (LocH bb18PBC0Circ) → E → ℂ)
    (henv : ∀ F, ∑ e : E, ‖env0 F e‖ ^ 2 = 1)
    (F : Finset (LocH bb18PBC0Circ)) :
    ∑ x : (Fin 1 → Bool) × ZMod 2, bb18AdaptiveCond adv env0 F x = 1 := by
  rw [Fintype.sum_prod_type, sum_fin1_bool]
  have hsum_z2 : ∀ f : ZMod 2 → ℝ, (∑ y : ZMod 2, f y) = f 0 + f 1 := fun f => by
    have hz : ({0, 1} : Finset (ZMod 2)) = Finset.univ := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rw [← hz, Finset.sum_insert (Finset.mem_singleton.not.mpr h01), Finset.sum_singleton]
  have hb0 : (∑ y : ZMod 2, bb18AdaptiveCond adv env0 F (fun _ => false, y)) =
      ∑ r : Pat 209,
        if bb18W0BranchDec r = false then recProbH bb18PBC0Circ adv.adv0 F (env0 F) r else 0 := by
    rw [hsum_z2]
    simp only [bb18AdaptiveCond, Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases z2_cases (bb18PBC0Dec r 0) with h | h <;>
      cases bb18W0BranchDec r <;>
      simp only [h, zero_ne_one, one_ne_zero, Bool.true_eq_false,
        and_true, and_false, ↓reduceIte, add_zero, zero_add]
  have hb1 : (∑ y : ZMod 2, bb18AdaptiveCond adv env0 F (fun _ => true, y)) =
      ∑ r : Pat 209,
        if bb18W0BranchDec r = true then recProbH bb18PBC1Circ adv.adv1 (bb18RestrictF1 F) (env0 F) r else 0 := by
    rw [hsum_z2]
    simp only [bb18AdaptiveCond, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases z2_cases (bb18PBC1Dec r 0) with h | h <;>
      cases bb18W0BranchDec r <;>
      simp only [h, zero_ne_one, one_ne_zero, Bool.false_eq_true,
        and_true, and_false, ↓reduceIte, add_zero, zero_add]
  rw [hb0, hb1]
  rw [recProbH_branch_sum_eq_nsq_prefix bb18PBC0Circ bb18PBC0_cxok adv.adv0 adv.valid0 F (env0 F)
      bb18PBCW0ReadSlots bb18W0BranchDec false bb18W0BranchDec_depends_on_readSlots
      bb18PBCW0LocLen bb18PBC_w0Len_le.1 bb18PBC0_w0Disjoint_prop,
    recProbH_branch_sum_eq_nsq_prefix bb18PBC1Circ bb18PBC1_cxok adv.adv1 adv.valid1 (bb18RestrictF1 F) (env0 F)
      bb18PBCW0ReadSlots bb18W0BranchDec true bb18W0BranchDec_depends_on_readSlots
      bb18PBCW0LocLen bb18PBC_w0Len_le.2 bb18PBC1_w0Disjoint_prop]
  have hpre := runKH_prefix_eq bb18PBC0Circ bb18PBC1Circ bb18PBCW0LocLen
    bb18PBC_w0Len_le.1 bb18PBC_w0Len_le.2 bb18Adaptive_prefix_eq adv.adv0 adv.adv1
    F (bb18RestrictF1 F)
    (fun k hk0 => by
      rw [bb18RestrictF1, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun ⟨_, h⟩ => h⟩)
    (fun k hk0 => adv.hprefix F k hk0)
    (init (env0 F)) bb18PBCW0LocLen le_rfl
  rw [← hpre, nsq_projBool_sum,
    nsq_runKH bb18PBC0Circ bb18PBC0_cxok adv.adv0 adv.valid0 F (init (env0 F)) bb18PBCW0LocLen,
    nsq_init (env0 F), henv F]

lemma bb18_skip_eq : bb18PBC0SkipIdxs = bb18PBC1SkipIdxs := by decide +kernel

private lemma bb18W0BranchDec_eq_b1 (r : Pat 209) :
    bb18W0BranchDec r =
      (linearDec bb18PBCW0SynRows [bb18PBC1OutRows[1]'(by decide)] bb18PBCW0BST.lookup r ⟨0, by simp⟩ == 1) := by
  have hrow1 : bb18PBC0OutRows[1]'(by decide) = bb18PBC1OutRows[1]'(by decide) := by decide
  unfold bb18W0BranchDec
  rw [hrow1]

/-- **Theorem A2 (End-to-End Quadratic TV Bound for Single-Block BB18 Adaptive Clifford+T PBC):**
Under any valid causal adversary and normalized operational local-stochastic noise law `P`
(supported on operational locations `bb18OpLocs`, i.e., outside the `97`-location block-prep mask)
satisfying `CoverAlgebra.LS P (fun _ => p)` (`0 ≤ p`):
`tvDist p_marg bb18AdaptiveIdealDist ≤ (5431.choose 2 : ℝ) * p ^ 2 = 14745165 * p ^ 2`. -/
theorem bb18AdaptivePBC_tv_bound {E : Type*} [Fintype E]
    (P : Finset (LocH bb18PBC0Circ) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hPop : ∀ F, P F ≠ 0 → F ⊆ bb18OpLocs)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : BB18CausalAdversary E)
    (env0 : Finset (LocH bb18PBC0Circ) → E → ℂ)
    (henv : ∀ F, ∑ e : E, ‖env0 F e‖ ^ 2 = 1) :
    let p_joint : (Fin 1 → Bool) × ZMod 2 → ℝ := fun x => ∑ F, P F * bb18AdaptiveCond adv env0 F x
    let p_marg : ZMod 2 → ℝ := fun y => ∑ b : Fin 1 → Bool, p_joint (b, y)
    tvDist p_marg bb18AdaptiveIdealDist ≤ ((5431 : ℕ).choose 2 : ℝ) * p ^ 2 := by
  intro p_joint p_marg
  let p_cond_eff : Finset (LocH bb18PBC0Circ) → (Fin 1 → Bool) × ZMod 2 → ℝ :=
    fun F x => if F ⊆ bb18OpLocs then bb18AdaptiveCond adv env0 F x else bb18AdaptiveIdealJoint x
  have hp_eff_nonneg : ∀ F x, 0 ≤ p_cond_eff F x := fun F x => by
    dsimp only [p_cond_eff]
    split_ifs
    · exact bb18AdaptiveCond_nonneg adv env0 F x
    · exact bb18AdaptiveIdealJoint_nonneg x
  have hp_eff_sum : ∀ F, ∑ x, p_cond_eff F x = 1 := fun F => by
    dsimp only [p_cond_eff]
    split_ifs
    · exact bb18AdaptiveCond_sum_one adv env0 henv F
    · exact bb18AdaptiveIdealJoint_sum_one
  have hp_eq : (fun x => ∑ F, P F * p_cond_eff F x) = p_joint := by
    ext x
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hP0 : P F = 0
    · rw [hP0, zero_mul, zero_mul]
    · dsimp only [p_cond_eff]; rw [if_pos (hPop F hP0)]
  have hp_marg_eq : (fun y => ∑ b : Fin 1 → Bool, ∑ F, P F * p_cond_eff F (b, y)) = p_marg := by
    ext y
    refine Finset.sum_congr rfl fun b _ => congrFun hp_eq (b, y)
  have hgood : ∀ (b : Fin 1 → Bool) (F : Finset (LocH bb18PBC0Circ)),
      (∀ _w : Fin 1, (F ∩ bb18OpLocs).card ≤ 1) →
      ∀ y : ZMod 2, p_cond_eff F (b, y) = bb18AdaptiveIdealJoint (b, y) := by
    intro b F hFcard y
    dsimp only [p_cond_eff]
    split_ifs with hsub
    · have hcard0 : F.card ≤ 1 := by
        have hc := hFcard 0
        rwa [Finset.inter_eq_left.mpr hsub] at hc
      have hskip0 : ∀ ℓ ∈ F, ℓ.val ∉ bb18PBC0SkipIdxs := fun ℓ hℓ => by
        have hmem := hsub hℓ
        simp only [bb18OpLocs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      have hcard1 : (bb18RestrictF1 F).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha c hc
        have ha' := (Finset.mem_filter.mp ha).2
        have hc' := (Finset.mem_filter.mp hc).2
        exact bb18Embed1_inj (Finset.card_le_one.mp hcard0 (bb18Embed1 a) ha' (bb18Embed1 c) hc')
      have hskip1 : ∀ ℓ ∈ bb18RestrictF1 F, ℓ.val ∉ bb18PBC1SkipIdxs := fun ℓ hℓ => by
        have hmem := (Finset.mem_filter.mp hℓ).2
        rw [← bb18_skip_eq]
        have hval : (bb18Embed1 ℓ).val = ℓ.val := finCast_val bb18PBC1_locs_le_0 ℓ
        rw [← hval]
        exact hskip0 (bb18Embed1 ℓ) hmem
      by_cases hb0 : b 0
      · have hres := condJoint_eq_ideal_of_masks bb18PBC1Circ bb18PBC1_cxok bb18PBC1_ord
          bb18PBC1SynRows bb18PBC1OutRows bb18PBC1SynCerts bb18PBC1Fixed23Certs
          bb18PBCW0SynRows bb18PBCW0SynCerts bb18PBC1SynBST.lookup bb18PBCW0BST.lookup
          bb18PBC1_detsOK bb18PBC1_fixed23OK bb18PBC1_w0DetsOK bb18PBC1_bst_zero
          bb18PBC_w0Bst_zero (by decide) bb18PBC1SkipIdxs bb18PBC1_dpOK bb18PBC1_w0DpOK
          adv.adv1 adv.valid1 (bb18RestrictF1 F) hcard1 hskip1 (env0 F) (henv F) true y
        simp only [↓reduceIte] at hres
        dsimp only [bb18AdaptiveCond, bb18AdaptiveIdealJoint]
        rw [if_pos hb0, if_pos hb0]
        refine (Finset.sum_congr rfl fun r _ => ?_).trans hres
        rw [bb18W0BranchDec_eq_b1 r]
        rfl
      · have hres := condJoint_eq_ideal_of_masks bb18PBC0Circ bb18PBC0_cxok bb18PBC0_ord
          bb18PBC0SynRows bb18PBC0OutRows bb18PBC0SynCerts bb18PBC0Fixed23Certs
          bb18PBCW0SynRows bb18PBCW0SynCerts bb18PBC0SynBST.lookup bb18PBCW0BST.lookup
          bb18PBC0_detsOK bb18PBC0_fixed23OK bb18PBC0_w0DetsOK bb18PBC0_bst_zero
          bb18PBC_w0Bst_zero (by decide) bb18PBC0SkipIdxs bb18PBC0_dpOK bb18PBC0_w0DpOK
          adv.adv0 adv.valid0 F hcard0 hskip0 (env0 F) (henv F) false y
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hres
        dsimp only [bb18AdaptiveCond, bb18AdaptiveIdealJoint]
        rw [if_neg hb0, if_neg hb0]
        refine (Finset.sum_congr rfl fun r _ => ?_).trans hres
        rfl
    · rfl
  have hwt := windowed_t1_tv_le (W := 1) P hPlaw hp hLS p_cond_eff hp_eff_nonneg hp_eff_sum
    bb18AdaptiveIdealJoint bb18AdaptiveIdealJoint_nonneg bb18AdaptiveIdealJoint_sum_one
    (fun _ _ => bb18OpLocs) (fun _ => 5431) (fun _ _ => bb18OpLocs_card) hgood
  have hwt_lhs : tvDist p_marg bb18AdaptiveIdealDist =
      (have p_joint := fun x => ∑ F, P F * p_cond_eff F x
       tvDist (fun o => ∑ b, p_joint (b, o)) fun o => ∑ b, bb18AdaptiveIdealJoint (b, o)) := by
    change tvDist p_marg bb18AdaptiveIdealDist =
      tvDist (fun y => ∑ b : Fin 1 → Bool, ∑ F, P F * p_cond_eff F (b, y)) bb18AdaptiveIdealDist
    rw [hp_marg_eq]
  have hwt_rhs : (∑ w : Fin 1, (((fun _ : Fin 1 => 5431) w).choose 2 : ℝ) * p ^ 2) =
      ((5431 : ℕ).choose 2 : ℝ) * p ^ 2 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact (le_of_eq hwt_lhs).trans (hwt.trans_eq hwt_rhs)

/-- **Theorem A3 (Full Single-Block Adaptive Clifford+T + Magic-State Distillation Bound):**
Composing `bb18AdaptivePBC_tv_bound` with an `RM15DistillGate` (`[[15, 1, 3]]` magic-state retry
protocol at physical error rate `p_dist` with `15 * p_dist ≤ 1/2`) bounds end-to-end TV distance
by `1135 * p_dist^2 + (5431.choose 2) * p^2 = 1135 * p_dist^2 + 14745165 * p^2`. -/
theorem bb18AdaptivePBC_with_rm15_distill_bound {E S_dist : Type*} [Fintype E]
    [Fintype S_dist] [DecidableEq S_dist]
    (P : Finset (LocH bb18PBC0Circ) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hPop : ∀ F, P F ≠ 0 → F ⊆ bb18OpLocs)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : BB18CausalAdversary E)
    (env0 : Finset (LocH bb18PBC0Circ) → E → ℂ)
    (henv : ∀ F, ∑ e : E, ‖env0 F e‖ ^ 2 = 1)
    {p_dist : ℝ} (hp_dist0 : 0 ≤ p_dist) (hp_dist_half : 15 * p_dist ≤ 1 / 2)
    (distGate : RM15DistillGate S_dist p_dist)
    (p_full : ZMod 2 → ℝ)
    (hDistBridge :
      let p_joint : (Fin 1 → Bool) × ZMod 2 → ℝ := fun x => ∑ F, P F * bb18AdaptiveCond adv env0 F x
      let p_marg : ZMod 2 → ℝ := fun y => ∑ b : Fin 1 → Bool, p_joint (b, y)
      tvDist p_full p_marg ≤
        CoverAlgebra.Pr distGate.P
          (CoverAlgebra.prefixEv distGate.R distGate.K ∪
            CoverAlgebra.firstAccept distGate.R distGate.Ev distGate.K)) :
    tvDist p_full bb18AdaptiveIdealDist ≤
      1135 * p_dist ^ 2 + ((5431 : ℕ).choose 2 : ℝ) * p ^ 2 := by
  let p_joint : (Fin 1 → Bool) × ZMod 2 → ℝ := fun x => ∑ F, P F * bb18AdaptiveCond adv env0 F x
  let p_marg : ZMod 2 → ℝ := fun y => ∑ b : Fin 1 → Bool, p_joint (b, y)
  have hTri := tvDist_triangle_le p_full p_marg bb18AdaptiveIdealDist
  have hDist := hDistBridge.trans (rm15DistillGate_fail_le hp_dist0 hp_dist_half distGate)
  have hCirc := bb18AdaptivePBC_tv_bound P hPlaw hPop hp hLS adv env0 henv
  exact hTri.trans (add_le_add hDist hCirc)

/-- **Non-Vacuity:** concrete operational local noise at rate `p ∈ (0, 1)` produces strictly
positive TV distance under adversarial single-qubit fault correlation on Branch 0. -/
theorem bb18AdaptivePBC_nonvacuous (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (adv : AdversaryH bb18PBC0Circ Unit) (env0 : Finset (LocH bb18PBC0Circ) → Unit → ℂ),
      adv.Valid ∧ EnvNormalizedH env0 ∧
        0 < tvDist (outDistH bb18PBC0Circ (Q.bern p) adv env0 bb18PBC0Dec)
          (idealDistH bb18PBC0Circ bb18PBC0Dec) :=
  bb18PBC0_nonvacuous p hp0 hp1

end HR
end FTQC
