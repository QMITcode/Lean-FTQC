/-
# Level 2: error-correction zeroing in a location template

`ec_zero_local`: in the local corrected frame of a location template, an output block whose error
correction has a zero slot at the start and no insertion in its EC part (the slot over ticks
`0..12`, data and slot over ticks `13..15`) is a codeword after the 16 ticks, whatever happened on
the data block before.
-/
import FTQC.Level2.EcZero
import FTQC.Level2.BridgeFrom

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

/-- the EC parts of a location: output block offset, slot offset -/
def ecPartsOf : Op n1 → List (ℕ × ℕ)
  | .prepZ _ => [(0, 11)]
  | .prepX _ => [(0, 11)]
  | .cx _ _ => [(0, 14), (7, 36)]
  | .idle _ => [(0, 7)]
  | _ => []

lemma ec_bridge_of (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    ecBridgeOK (ltypeOf o) off s := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := h; exact ec_bridge_pz
  · obtain ⟨rfl, rfl⟩ := h; exact ec_bridge_px
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ec_bridge_cx0
    · exact ec_bridge_cx7
  · obtain ⟨rfl, rfl⟩ := h; exact ec_bridge_id
  all_goals exact absurd h (by simp)

lemma sb_code (x z : ℕ) (hx : x < 128) (hz : z < 128) :
    isCode (mK SB (fun _ => (0, 0)) (x, z) 3).1 = true ∧
      isCode (mK SB (fun _ => (0, 0)) (x, z) 3).2 = true := by
  have hhi : x / 8 < 16 := by omega
  have hall : ∀ hi < 16, sbCodeOK hi = true := by
    intro hi h
    interval_cases hi
    all_goals first
      | exact SB_code_0 | exact SB_code_1 | exact SB_code_2 | exact SB_code_3 | exact SB_code_4
      | exact SB_code_5 | exact SB_code_6 | exact SB_code_7 | exact SB_code_8 | exact SB_code_9
      | exact SB_code_10 | exact SB_code_11 | exact SB_code_12 | exact SB_code_13
      | exact SB_code_14 | exact SB_code_15
  have h := hall (x / 8) hhi
  unfold sbCodeOK at h
  have h1 := List.all_eq_true.mp h (x % 8) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have h2 := List.all_eq_true.mp h1 z (List.mem_range.mpr hz)
  rw [show 8 * (x / 8) + x % 8 = x by omega] at h2
  simpa [Bool.and_eq_true] using h2

lemma KprocFrom_SA_zero (t : ℕ) :
    KprocFrom (locCircL SA) (locSteps SA) (fun _ => 0) 0 t = 0 := by
  have := mK_soundL SA SA_idx (fun _ => (0, 0)) (0, 0) t
  rw [mK_zero_before SA SA_zero _ t (fun _ _ => rfl)] at this
  simp only [mPP, toPat_zero] at this
  exact this.symm

lemma mapB_slot (off s i : ℕ) (hi : i < 22) : (mapB off s).getD (7 + i) 0 = (mapA s).getD i 0 := by
  simp only [mapB, mapA, gd_app, gd_mr, List.length_map, List.length_range]
  rw [if_neg (by omega), if_pos (by omega), if_pos hi]
  simp

lemma patBits_lt128 {M : ℕ} [NeZero M] (off s : ℕ) (x : Pat M × Pat M)
    (hx : pullP (N := M) (mapA s) SA.m x = 0) :
    patBits (pullP (N := M) (mapB off s) SB.m x).1 < 128 ∧
      patBits (pullP (N := M) (mapB off s) SB.m x).2 < 128 := by
  have hb : ∀ (f : Pat M), (∀ i : Fin SA.m, f (gat (mapA s) i.val) = 0) →
      patBits (fun i : Fin SB.m => f (gat (mapB off s) i.val)) < 128 := by
    intro f hf
    rw [show (128 : ℕ) = 2 ^ 7 from rfl]
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi29 : i < SB.m
    · rw [patBits_bit _ _ hi29]
      have h22 : i - 7 < SA.m := by
        have : SB.m = 29 := rfl; have : SA.m = 22 := rfl; omega
      have hg : (gat (mapB off s) i : Fin M) = gat (mapA s) (i - 7) := by
        simp only [gat]; rw [show i = 7 + (i - 7) by omega, mapB_slot off s _ (by
          have : SA.m = 22 := rfl; omega)]; simp
      simp only
      rw [hg, hf ⟨i - 7, h22⟩]; decide
    · apply Nat.testBit_lt_two_pow
      have : patBits (fun i : Fin SB.m => f (gat (mapB off s) i.val)) < 2 ^ SB.m := by
        unfold patBits
        have key : ∀ l : List Bool, l.foldr Nat.bit 0 < 2 ^ l.length := by
          intro l; induction l with
          | nil => simp
          | cons b l ih => simp only [List.foldr_cons, List.length_cons, pow_succ]
                           cases b <;> simp [Nat.bit_val] <;> omega
        simpa using key ((List.finRange SB.m).map fun i => decide (f (gat (mapB off s) i.val) = 1))
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  exact ⟨hb x.1 fun i => congrFun h1 i, hb x.2 fun i => congrFun h2 i⟩

lemma patBits_mod128 (m : ℕ) (hm : 7 ≤ m) (X : ℕ) : patBits (toPat m X) % 128 = X % 128 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 7
  · simp only [hi, decide_true, Bool.true_and]
    rw [patBits_bit _ _ (by omega)]
    simp only [toPat]
    by_cases h : X.testBit i = true <;> simp [h]
  · simp [hi]

/-- **Error-correction zeroing.** -/
theorem ec_zero_local (o : Op n1) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf o)
    (ins : ℕ → Pat (ltypeOf o).m × Pat (ltypeOf o).m) (u : Pat (ltypeOf o).m × Pat (ltypeOf o).m)
    (hu : pullP (N := (ltypeOf o).m) (mapA s) SA.m u = 0)
    (hA : ∀ j < 13, pullP (N := (ltypeOf o).m) (mapA s) SA.m (ins j) = 0)
    (hB : ∀ j < 3, pullP (N := (ltypeOf o).m) (mapB off s) SB.m (ins (13 + j)) = 0) :
    syn (patBits (pullP (N := (ltypeOf o).m) (mapB off s) SB.m
      (KprocFrom (locCirc o) (locSteps (ltypeOf o)) ins u 16)).1 % 128) = 0 ∧
    syn (patBits (pullP (N := (ltypeOf o).m) (mapB off s) SB.m
      (KprocFrom (locCirc o) (locSteps (ltypeOf o)) ins u 16)).2 % 128) = 0 := by
  obtain ⟨hgA, hgB, hA1, hA2, hA3, hB1, hB2, hB3⟩ := ec_bridge_of o off s hpart
  have hgt : ∀ st ∈ locSteps (ltypeOf o), st.target.length = 7 := fun st hst => by
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hst; simp [locStep]
  set v := KprocFrom (locCirc o) (locSteps (ltypeOf o)) ins u
  -- the slot after the preparation phase is zero
  have hpA := bridgeFrom (locCirc o) (locSteps (ltypeOf o)) ins u (locCircL SA) (locSteps SA)
    (mapA s) hgA SA_steps hgt 0 13 hA1 hA2 hA3 13 le_rfl
  simp only [Nat.zero_add] at hpA
  have hslot : pullP (N := (ltypeOf o).m) (mapA s) SA.m (v 13) = 0 := by
    rw [hpA, show KprocFrom (locCirc o) (locSteps (ltypeOf o)) ins u 0 = u from rfl, hu,
      KprocFrom_congr _ _ _ (fun _ => 0) _ 13 (fun j hj => hA j hj), KprocFrom_SA_zero]
  -- the syndrome phase
  have hpB := bridgeFrom (locCirc o) (locSteps (ltypeOf o)) ins u (locCircL SB) (locSteps SB)
    (mapB off s) hgB SB_steps hgt 13 3 hB1 hB2 hB3 3 le_rfl
  rw [KprocFrom_congr _ _ _ (fun _ => 0) _ 3 (fun j hj => hB j hj)] at hpB
  set w := patMask (pullP (N := (ltypeOf o).m) (mapB off s) SB.m (v 13))
  have hw : pullP (N := (ltypeOf o).m) (mapB off s) SB.m (v 13) = mPP SB.m w := (mPP_patMask _).symm
  rw [hw] at hpB
  have hmk := mK_soundL SB SB_idx (fun _ => (0, 0)) w 3
  have hz : (fun _ : ℕ => mPP SB.m (0, 0)) = fun _ => (0 : Pat SB.m × Pat SB.m) := by
    funext j; simp [mPP, toPat_zero]; rfl
  rw [hz] at hmk
  rw [show (16 : ℕ) = 13 + 3 from rfl, hpB, ← hmk]
  obtain ⟨hw1, hw2⟩ := patBits_lt128 off s (v 13) hslot
  obtain ⟨c1, c2⟩ := sb_code w.1 w.2 hw1 hw2
  simp only [mPP]
  rw [patBits_mod128 _ (by decide), patBits_mod128 _ (by decide)]
  simp only [isCode, beq_iff_eq] at c1 c2
  exact ⟨c1, c2⟩

end L2

end Q

end FTQC
