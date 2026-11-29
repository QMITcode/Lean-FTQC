/-
# Level 2: the start frame of a location is a codeword plus residuals

At the start of its macro step a location's local frame is zero on its fresh qubits (`fresh_zero`)
and so lives on its input blocks (`coverOK`). Each input block is the data block of a level-1 qubit
(`map_in`); splitting each block into codeword and residual (`split1`, `split2`) gives
`u_split`: the start mask is a codeword plus a residual which is zero on every block whose data
block has zero syndromes, and in any case of weight at most one on a single block when all but one
of the blocks have zero syndromes.
-/
import FTQC.Level2.Glue8
import FTQC.Level2.Glue5

namespace FTQC

namespace Q

namespace L2

open Finset

section bits

variable {N : ℕ} [NeZero N]

lemma patBits_lt' {m : ℕ} (x : Pat m) : patBits x < 2 ^ m := by
  unfold patBits
  have key : ∀ l : List Bool, l.foldr Nat.bit 0 < 2 ^ l.length := by
    intro l; induction l with
    | nil => simp
    | cons b l ih => simp only [List.foldr_cons, List.length_cons, pow_succ]
                     cases b <;> simp [Nat.bit_val] <;> omega
  simpa using key ((List.finRange m).map fun i => decide (x i = 1))

lemma patBits_bound {m : ℕ} (x : Pat m) (B : ℕ) (h : ∀ i (hi : i < m), x ⟨i, hi⟩ = 1 → i < B) :
    patBits x < 2 ^ B := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases him : i < m
  · rw [patBits_bit _ _ him]
    simp only [decide_eq_false_iff_not]
    intro h1; have := h i him h1; omega
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (patBits_lt' x)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- a block of a pulled pattern is the pattern pulled along the block's map -/
lemma blk_pull {m : ℕ} (mp mp2 : List ℕ) (ob : ℕ) (hob : ob + 7 ≤ m)
    (h : ∀ i < 7, mp.getD (ob + i) 0 = mp2.getD i 0) (x : Pat N) :
    patBits (fun i : Fin m => x (gat mp i.val)) / 2 ^ ob % 128 =
      patBits (fun i : Fin 7 => x (gat mp2 i.val)) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 7
  · rw [show i + ob = ob + i by omega, patBits_bit _ _ (by omega), patBits_bit _ _ hi]
    simp only [hi, decide_true, Bool.true_and, gat]
    simp only [h i hi]
    rfl
  · simp only [hi, decide_false, Bool.false_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (patBits_lt' _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the data block of level-1 qubit `q` has zero syndromes -/
def blkS (K : Pat N × Pat N) (q : ℕ) : Prop :=
  syn (patBits (pullP (N := N) (dataMap q) 7 K).1) = 0 ∧
    syn (patBits (pullP (N := N) (dataMap q) 7 K).2) = 0

end bits

variable {n1 : ℕ}

/-- the level-1 qubit of the block at offset `ob` of a location -/
def blkQ : Op n1 → ℕ → ℕ
  | .cx c t, ob => if ob = 0 then c.val else t.val
  | .prepZ q, _ => q.val
  | .prepX q, _ => q.val
  | .idle q, _ => q.val
  | .measZ q, _ => q.val
  | .measX q, _ => q.val

lemma inb_shape (o : Op n1) :
    (ltypeOf o).inb = [] ∨ (ltypeOf o).inb = [0] ∨ (ltypeOf o).inb = [0, 7] := by
  cases o <;> simp [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx]

lemma inb_m (o : Op n1) : ∀ ob ∈ (ltypeOf o).inb, ob + 7 ≤ (ltypeOf o).m := by
  cases o <;> simp [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx]

lemma inb_len (o : Op n1) : ∀ ob ∈ (ltypeOf o).inb, ob + 7 ≤ 7 * (ltypeOf o).inb.length := by
  cases o <;> simp [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx]

/-- the input blocks of a location are data blocks -/
lemma map_in (p : Op n1 × ℕ) (ob : ℕ) (hob : ob ∈ (ltypeOf p.1).inb) :
    ∀ i < 7, (mapOf p).getD (ob + i) 0 = (dataMap (blkQ p.1 ob)).getD i 0 := by
  obtain ⟨o, e⟩ := p
  intro i hi
  cases o <;> simp only [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hob
  · rcases hob with rfl | rfl <;>
      simp only [mapOf, locMap, blkQ, dataMap, slotMap, gd_app, gd_mr, List.length_append,
        List.length_map, List.length_range] <;> split_ifs <;> first | omega | simp_all
  all_goals subst hob; simp only [mapOf, locMap, blkQ, dataMap, ecMap, slotMap, gd_app, gd_mr,
    List.length_append, List.length_map, List.length_range] <;> split_ifs <;> first | omega | simp_all

variable (C1 : Circuit n1) [NeZero n1] [NeZero (concN C1)]

/-- **The start frame is a codeword plus residuals.** -/
theorem u_split (F : L2Facts C1) (σ : ℕ → Pat (concN C1) × Pat (concN C1))
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (ob0 : ℕ)
    (hcl : ∀ ob ∈ (ltypeOf p.1).inb, ob ≠ ob0 →
      blkS (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)) (blkQ p.1 ob)) :
    ∃ c r, CodeIn (ltypeOf p.1) c ∧ (r = (0, 0) ∨ ResOne (ltypeOf p.1) r) ∧
      uM C1 σ t p = pxor c r ∧
      ((∀ ob ∈ (ltypeOf p.1).inb,
        blkS (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)) (blkQ p.1 ob)) →
        r = (0, 0)) := by
  set K := Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t) with hK
  have hu1 : (uM C1 σ t p).1 = patBits (fun i : Fin (ltypeOf p.1).m => K.1 (gat (mapOf p) i.val)) :=
    rfl
  have hu2 : (uM C1 σ t p).2 = patBits (fun i : Fin (ltypeOf p.1).m => K.2 (gat (mapOf p) i.val)) :=
    rfl
  -- the frame lives on the input blocks
  have hbd : ∀ x : Pat (concN C1), (x = K.1 ∨ x = K.2) →
      patBits (fun i : Fin (ltypeOf p.1).m => x (gat (mapOf p) i.val)) <
        2 ^ (7 * (ltypeOf p.1).inb.length) := by
    intro x hx
    apply patBits_bound
    intro i hi hx1
    have hfz := fresh_zero C1 F σ hσs t ht p hp i hi
    by_cases hfr : (ltypeOf p.1).fresh.testBit i = true
    · rcases hx with rfl | rfl
      · rw [(hfz hfr).1] at hx1; exact absurd hx1 zero_ne_one
      · rw [(hfz hfr).2] at hx1; exact absurd hx1 zero_ne_one
    · have hc := List.all_eq_true.mp (coverOK_types p.1) i (List.mem_range.mpr hi)
      simp only [hfr, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨o, ho, h1, h2⟩ := hc
      have := inb_len p.1 o ho
      omega
  have hb1 := hbd K.1 (Or.inl rfl)
  have hb2 := hbd K.2 (Or.inr rfl)
  rw [← hu1] at hb1
  rw [← hu2] at hb2
  -- block syndromes
  have hsyn : ∀ ob ∈ (ltypeOf p.1).inb, blkS K (blkQ p.1 ob) →
      syn ((uM C1 σ t p).1 / 2 ^ ob % 128) = 0 ∧ syn ((uM C1 σ t p).2 / 2 ^ ob % 128) = 0 := by
    intro ob hob hs
    rw [hu1, hu2, blk_pull (mapOf p) (dataMap (blkQ p.1 ob)) ob (inb_m p.1 ob hob)
      (map_in p ob hob) K.1, blk_pull (mapOf p) (dataMap (blkQ p.1 ob)) ob (inb_m p.1 ob hob)
      (map_in p ob hob) K.2]
    exact hs
  set u := uM C1 σ t p with hu
  rcases inb_shape p.1 with h | h | h
  · -- no input block: the frame is zero
    rw [h] at hb1 hb2
    simp only [List.length_nil, Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hb1 hb2
    refine ⟨(0, 0), (0, 0), ⟨[], by simp, rfl⟩, Or.inl rfl, ?_, fun _ => rfl⟩
    simp [pxor, Prod.ext_iff, hb1, hb2]
  · -- one input block
    rw [h] at hb1 hb2
    simp only [List.length_singleton, Nat.mul_one] at hb1 hb2
    have h0 : (0 : ℕ) ∈ (ltypeOf p.1).inb := by rw [h]; simp
    obtain ⟨hc, he⟩ := split1 p.1 h0 u hb1 hb2
    have hmod : ∀ y, y < 2 ^ 7 → y / 2 ^ 0 % 128 = y := fun y hy => by
      rw [pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt hy
    refine ⟨_, (resOf u.1, resOf u.2), hc, Or.inr ?_, he, fun hall => ?_⟩
    · obtain ⟨a, ha, ea⟩ := resOf_form u.1 hb1
      obtain ⟨b, hb, eb⟩ := resOf_form u.2 hb2
      exact ⟨0, h0, a, ha, b, hb, by rw [ea, eb]; simp⟩
    · have hs := hsyn 0 h0 (hall 0 h0)
      rw [hmod _ hb1, hmod _ hb2] at hs
      rw [resOf_zero _ hs.1, resOf_zero _ hs.2]
  · -- two input blocks
    rw [h] at hb1 hb2
    simp only [List.length_cons, List.length_nil] at hb1 hb2
    have h0 : (0 : ℕ) ∈ (ltypeOf p.1).inb := by rw [h]; simp
    have h7 : (7 : ℕ) ∈ (ltypeOf p.1).inb := by rw [h]; simp
    obtain ⟨hc, he⟩ := split2 p.1 h0 h7 u hb1 hb2
    have e0 : ∀ y : ℕ, y / 2 ^ 0 % 128 = y % 128 := fun y => by rw [pow_zero, Nat.div_one]
    have e7 : ∀ y : ℕ, y / 2 ^ 7 % 128 = y / 128 % 128 := fun y => rfl
    have hs0 := hsyn 0 h0
    have hs7 := hsyn 7 h7
    rw [e0, e0] at hs0
    rw [e7, e7] at hs7
    have hm : ∀ y : ℕ, y % 128 < 128 := fun y => Nat.mod_lt _ (by norm_num)
    have hres7 : ∀ y : ℕ, ∃ a < 8, resOf (y / 128 % 128) * 128 =
        if a = 0 then 0 else 2 ^ (7 + a - 1) := by
      intro y
      obtain ⟨a, ha, ea⟩ := resOf_form _ (hm (y / 128))
      refine ⟨a, ha, ?_⟩
      rw [ea]
      split_ifs with ha0
      · rfl
      · rw [show 7 + a - 1 = (a - 1) + 7 by omega, pow_add]; rfl
    refine ⟨_, _, hc, ?_, he, fun hall => ?_⟩
    · by_cases hob : ob0 = 7
      · -- block 0 is clean
        have hc0 := hs0 (hcl 0 h0 (by omega))
        rw [resOf_zero _ hc0.1, resOf_zero _ hc0.2, Nat.zero_xor, Nat.zero_xor]
        obtain ⟨a, ha, ea⟩ := hres7 u.1
        obtain ⟨b, hb, eb⟩ := hres7 u.2
        exact Or.inr ⟨7, h7, a, ha, b, hb, by rw [ea, eb]⟩
      · -- block 7 is clean
        have hc7 := hs7 (hcl 7 h7 fun e => hob e.symm)
        rw [resOf_zero _ hc7.1, resOf_zero _ hc7.2, Nat.zero_mul, Nat.xor_zero, Nat.xor_zero]
        obtain ⟨a, ha, ea⟩ := resOf_form _ (hm u.1)
        obtain ⟨b, hb, eb⟩ := resOf_form _ (hm u.2)
        exact Or.inr ⟨0, h0, a, ha, b, hb, by rw [ea, eb]; simp⟩
    · have hc0 := hs0 (hall 0 h0)
      have hc7 := hs7 (hall 7 h7)
      rw [resOf_zero _ hc0.1, resOf_zero _ hc0.2, resOf_zero _ hc7.1, resOf_zero _ hc7.2]
      rfl

end L2

end Q

end FTQC
