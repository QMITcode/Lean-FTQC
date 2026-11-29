/-
# Level 2: encoded patterns and their pieces

* `layout_data`, `layout_rest`: the map of a location puts local qubit `i < 7 nq` on data qubit
  `7 q + i % 7` of its level-1 qubit `q = qubits[i / 7]`, and the other local qubits at or above
  `7 n1` (extras and ancilla slots).
* `encP P`: the encoded image of a level-1 pattern pair: every qubit of block `q` carries the value
  at `q` (transversal logical operators). `stabG q g`: Steane stabilizer generator `g` of block
  `q` (`g % 6 < 3`: X type, Hamming row `g % 3`).
* `placed_enc`, `placed_gen`, `placed_row`: the placed certificate pieces are restrictions of
  `encP`, are `stabG`, and are the global rows.
-/
import FTQC.Level2.Reach

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

lemma gd_app (l1 l2 : List ℕ) (i : ℕ) :
    (l1 ++ l2).getD i 0 = if i < l1.length then l1.getD i 0 else l2.getD (i - l1.length) 0 := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega)]

lemma gd_mr (a k i : ℕ) : ((List.range k).map (a + ·)).getD i 0 = if i < k then a + i else 0 := by
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

lemma layout_data (e : ℕ) (o : Op n1) (i : ℕ) (hi : i < 7 * (ltypeOf o).nq) :
    (locMap n1 e o).getD i 0 = 7 * (o.qubits.map Fin.val).getD (i / 7) 0 + i % 7 := by
  cases o with
  | cx c t =>
    simp only [ltypeOf, LT_cx] at hi
    simp only [locMap, dataMap, slotMap, gd_app, gd_mr, List.length_append, List.length_map,
      List.length_range, Op.qubits, List.map_cons, List.map_nil]
    rcases Nat.lt_or_ge i 7 with h | h
    · rw [show i / 7 = 0 by omega]; simp; split_ifs <;> omega
    · rw [show i / 7 = 1 by omega]; simp; split_ifs <;> omega
  | _ =>
    simp only [ltypeOf, LT_pz, LT_px, LT_id, LT_mz, LT_mx] at hi
    simp only [locMap, prepMap, dataMap, slotMap, ecMap, gd_app, gd_mr, List.length_append,
      List.length_map, List.length_range, Op.qubits, List.map_cons, List.map_nil]
    rw [show i / 7 = 0 by omega]; simp; split_ifs <;> omega

lemma layout_rest (e : ℕ) (o : Op n1) (i : ℕ) (h1 : 7 * (ltypeOf o).nq ≤ i)
    (h2 : i < (ltypeOf o).m) : 7 * n1 ≤ (locMap n1 e o).getD i 0 := by
  cases o <;> simp only [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx] at h1 h2 <;>
    simp only [locMap, prepMap, dataMap, slotMap, ecMap, gd_app, gd_mr, List.length_append,
      List.length_map, List.length_range] <;> split_ifs <;> omega

lemma nq_eq (o : Op n1) : (ltypeOf o).nq = o.qubits.length := by cases o <;> rfl

lemma nq_le (o : Op n1) : 7 * (ltypeOf o).nq ≤ (ltypeOf o).m := by
  cases o
  · exact (by decide : 7 * LT_pz.nq ≤ LT_pz.m)
  · exact (by decide : 7 * LT_px.nq ≤ LT_px.m)
  · exact (by decide : 7 * LT_cx.nq ≤ LT_cx.m)
  · exact (by decide : 7 * LT_id.nq ≤ LT_id.m)
  · exact (by decide : 7 * LT_mz.nq ≤ LT_mz.m)
  · exact (by decide : 7 * LT_mx.nq ≤ LT_mx.m)

lemma blk_eq (o : Op n1) : (ltypeOf o).blk = (List.range (ltypeOf o).nq).map (7 * ·) := by
  cases o <;> rfl

/-! ## Bits -/

lemma testBit_127_mul (o i : ℕ) : (127 * 2 ^ o).testBit i = decide (o ≤ i ∧ i < o + 7) := by
  rw [Nat.testBit_mul_two_pow, show (127 : ℕ) = 2 ^ 7 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : o ≤ i <;> simp [h] <;> omega

lemma ite_testBit (b : Bool) (x i : ℕ) : (if b = true then x else 0).testBit i = (b && x.testBit i) := by
  cases b <;> simp

lemma encN_bit (o : Op n1) (a i : ℕ) :
    (encN (ltypeOf o).blk a).testBit i = (decide (i < 7 * (ltypeOf o).nq) && a.testBit (i / 7)) := by
  cases o with
  | cx c t =>
    simp only [ltypeOf, LT_cx, encN, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_xor, Nat.testBit_xor, ite_testBit,
      testBit_127_mul]
    by_cases h1 : i < 7
    · rw [show i / 7 = 0 by omega]
      simp [h1, show ¬ 7 ≤ i by omega, show i < 14 by omega]
    · by_cases h2 : i < 14
      · rw [show i / 7 = 1 by omega]
        simp [h1, h2, show 7 ≤ i by omega]
      · simp [h1, h2, show ¬ i < 7 by omega]
  | _ =>
    simp only [ltypeOf, LT_pz, LT_px, LT_id, LT_mz, LT_mx, encN, List.zipIdx_cons,
      List.zipIdx_nil, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Nat.zero_xor, ite_testBit, testBit_127_mul]
    by_cases h1 : i < 7
    · rw [show i / 7 = 0 by omega]
      simp [h1]
    · simp [h1]

lemma hrow_lt (g : ℕ) : hrows.getD (g % 3) 0 < 2 ^ 7 := by
  have : g % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (g % 3) <;> decide

lemma testBit_hrow_mul (g o i : ℕ) :
    (hrows.getD (g % 3) 0 * 2 ^ o).testBit i =
      (decide (o ≤ i ∧ i < o + 7) && (hrows.getD (g % 3) 0).testBit (i - o)) := by
  rw [Nat.testBit_mul_two_pow]
  by_cases h : o ≤ i
  · by_cases h' : i < o + 7
    · simp [h, h']
    · have : (hrows.getD (g % 3) 0).testBit (i - o) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow_lt g) (Nat.pow_le_pow_right (by norm_num)
          (by omega)))
      simp only [h, h', this, decide_false, Bool.false_and, and_false, Bool.and_false]
  · simp [h]

/-- bits of a level-1 pattern on a list of qubits -/
def bitsOf (qs : List (Fin n1)) (x : Pat n1) : ℕ := (qs.map fun q => decide (x q = 1)).foldr Nat.bit 0

lemma bitsOf_bit (qs : List (Fin n1)) (x : Pat n1) (i : ℕ) (hi : i < qs.length) :
    (bitsOf qs x).testBit i = decide (x qs[i] = 1) := by
  unfold bitsOf
  rw [testBit_foldr_bit, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

lemma bitsOf_lt (qs : List (Fin n1)) (x : Pat n1) : bitsOf qs x < 2 ^ qs.length := by
  unfold bitsOf
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons, pow_succ]
    cases decide (x q = 1) <;> simp [Nat.bit_val] <;> omega

lemma zb_decide (v : ZMod 2) : zb (decide (v = 1)) = v := by
  fin_cases v <;> rfl

/-! ## Encoded patterns -/

variable {N : ℕ} [NeZero N]

/-- the encoded image of a level-1 pattern pair -/
def encP (n1 : ℕ) (P : Pat n1 × Pat n1) : Pat N × Pat N :=
  (fun Q => if h : Q.val / 7 < n1 then P.1 ⟨Q.val / 7, h⟩ else 0,
   fun Q => if h : Q.val / 7 < n1 then P.2 ⟨Q.val / 7, h⟩ else 0)

/-- Steane stabilizer generator `g` of block `q` -/
def stabG (q : Fin n1) (g : ℕ) : Pat N × Pat N :=
  let s : Pat N := fun Q =>
    if Q.val / 7 = q.val then zb ((hrows.getD (g % 3) 0).testBit (Q.val % 7)) else 0
  if g % 6 < 3 then (s, 0) else (0, s)

lemma encP_add (P P' : Pat n1 × Pat n1) :
    (encP n1 (P + P') : Pat N × Pat N) = encP n1 P + encP n1 P' := by
  simp only [encP]
  refine Prod.ext ?_ ?_ <;> funext Q <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    split_ifs <;> simp

/-- the value of a placed mask pattern at the image of local qubit `i` -/
lemma placeM_at {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (v : ℕ × ℕ) (i : Fin m) :
    (placeP mp m (mPP m v) : Pat N × Pat N).1 (gat mp i.val) = zb (v.1.testBit i.val) ∧
      (placeP mp m (mPP m v) : Pat N × Pat N).2 (gat mp i.val) = zb (v.2.testBit i.val) := by
  obtain ⟨h1, h2⟩ := placeP_at mp hinj (mPP m v) i
  rw [h1, h2]; exact ⟨rfl, rfl⟩

end L2

end Q

end FTQC
