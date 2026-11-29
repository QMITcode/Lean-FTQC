/-
# Level 2: local corrected frames

* `KprocFrom_shift`: adding to the start a pattern whose plain propagation has zero parity on every
  key row read by the steps changes no correction; the corrected frame shifts by the plain
  propagation.
* `mK`: the local corrected frame of a location type on bitmasks; `mK_sound`: it is `KprocFrom`
  of the local circuit and local steps.
-/
import FTQC.Level2.BridgeConc

namespace FTQC

namespace Q

namespace L2

open Finset

/-! ## Key-silent patterns -/

section Shift

variable {m : ℕ}

/-- plain propagation through the first `t` ticks -/
def plainT (Cl : Circuit m) (t : ℕ) (w : Pat m × Pat m) : Pat m × Pat m :=
  propPat ((Cl.ticks.take t).flatten) w

lemma plainT_succ (Cl : Circuit m) (t : ℕ) (w : Pat m × Pat m) :
    plainT Cl (t + 1) w = propPat (tickOps Cl t) (plainT Cl t w) := by
  unfold plainT tickOps
  by_cases ht : t < Cl.ticks.length
  · rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatten_append,
      propPat, List.foldl_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some]
    simp [propPat]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

lemma keyN_add (s : GStep) (x y : Pat m) (hy : ∀ r ∈ s.keys, dot (rowP r) y = 0) :
    keyN s (x + y) = keyN s x := by
  unfold keyN
  generalize s.keys = l at hy
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldr_cons, List.foldr_cons, dot_add_right, hy r (by simp), add_zero,
      ih fun r' h => hy r' (by simp [h])]

lemma corrAt_add (gs : List GStep) (t : ℕ) (K w : Pat m × Pat m)
    (hw : ∀ s ∈ gs, s.tick = t → ∀ r ∈ s.keys, dot (rowP r) w.1 = 0) :
    corrAt gs t (K + w) = corrAt gs t K := by
  unfold corrAt
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [List.mem_filter, beq_iff_eq] at hs
  rw [Prod.fst_add, keyN_add s _ _ (hw s hs.1 hs.2)]

/-- **Key-silent patterns shift the corrected frame.** -/
theorem KprocFrom_shift (Cl : Circuit m) (ls : List GStep) (ins : ℕ → Pat m × Pat m)
    (v0 w : Pat m × Pat m)
    (hw : ∀ s ∈ ls, ∀ r ∈ s.keys, dot (rowP r) (plainT Cl (s.tick + 1) w).1 = 0) :
    ∀ t, KprocFrom Cl ls ins (v0 + w) t = KprocFrom Cl ls ins v0 t + plainT Cl t w := by
  intro t
  induction t with
  | zero => simp [KprocFrom, plainT, propPat]
  | succ t ih =>
    simp only [KprocFrom]
    rw [ih, propPat_add, ← plainT_succ]
    have e : propPat (tickOps Cl t) (KprocFrom Cl ls ins v0 t) + plainT Cl (t + 1) w + ins t =
        (propPat (tickOps Cl t) (KprocFrom Cl ls ins v0 t) + ins t) + plainT Cl (t + 1) w := by
      abel
    rw [e, corrAt_add ls t _ _ (fun s hs hst r hr => by rw [← hst]; exact hw s hs r hr)]
    abel

end Shift

/-! ## Local corrected frames on bitmasks -/

section Mask

variable {n1 : ℕ}

/-- the key of a step, read from an X mask -/
def mkey (L : LType) (keys : List ℕ) (x : ℕ) : ℕ :=
  keys.foldr (fun i acc => Nat.bit (parN L.m (rowMask (L.rows.getD i []) &&& x)) acc) 0

/-- the corrections of tick `t`, read from an X mask -/
def mcorr (L : LType) (t : ℕ) (x : ℕ) : ℕ × ℕ :=
  (L.steps.filter fun s => s.tick == t).foldr (fun s acc =>
    let msk := (lookupT (mkey L s.keys x) s.table % 128) * 2 ^ s.target
    if s.zsec then (acc.1, acc.2 ^^^ msk) else (acc.1 ^^^ msk, acc.2)) (0, 0)

/-- the local corrected frame on bitmasks -/
def mK (L : LType) (ins : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => v0
  | t + 1 =>
    let v := mprop (L.tpl.getD t []) (mK L ins v0 t)
    let v' := (v.1 ^^^ (ins t).1, v.2 ^^^ (ins t).2)
    let c := mcorr L t v'.1
    (v'.1 ^^^ c.1, v'.2 ^^^ c.2)

lemma mPP_xor2 (m : ℕ) (v a : ℕ × ℕ) : mPP m (v.1 ^^^ a.1, v.2 ^^^ a.2) = mPP m v + mPP m a := by
  simp only [mPP, toPat_xor]; rfl

lemma mPP_step_z (m : ℕ) (F : ℕ × ℕ) (msk : ℕ) :
    mPP m (F.1, F.2 ^^^ msk) = mPP m F + mPP m (0, msk) := by
  simp only [mPP, toPat_xor, toPat_zero]; ext <;> simp

lemma mPP_step_x (m : ℕ) (F : ℕ × ℕ) (msk : ℕ) :
    mPP m (F.1 ^^^ msk, F.2) = mPP m F + mPP m (msk, 0) := by
  simp only [mPP, toPat_xor, toPat_zero]; ext <;> simp

lemma tickOps_locCirc (o : Op n1) (t : ℕ) :
    tickOps (locCirc o) t = ((ltypeOf o).tpl.getD t []).map (OpN.loc (ltypeOf o).m) := by
  simp only [tickOps, locCirc, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (ltypeOf o).tpl[t]? with _ | tk <;> rfl

lemma rowP_toPat (m : ℕ) (r : List ℕ) : (rowP r : Pat m) = toPat m (rowMask r) := by
  funext q
  simp only [rowP, toPat, rowMask_bit, decide_eq_true_eq]

lemma keyN_locStep (L : LType) (s : CStep) (x : ℕ) :
    keyN (locStep L s) (toPat L.m x) = mkey L s.keys x := by
  unfold keyN mkey locStep
  simp only
  generalize s.keys = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, rowP_toPat, dot_toPat, Nat.land_comm]
    congr 1
    cases parN L.m (x &&& rowMask (L.rows.getD i [])) <;> rfl

lemma blockPat_mask (m target M : ℕ) :
    (blockPat ((List.range 7).map (target + ·)) M : Pat m) = toPat m ((M % 128) * 2 ^ target) := by
  funext i
  simp only [blockPat, toPat, Nat.testBit_mul_two_pow, show (128 : ℕ) = 2 ^ 7 from rfl,
    Nat.testBit_mod_two_pow, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  have hiff : (∃ j, j < 7 ∧ M.testBit j = true ∧ ((List.range 7).map (target + ·)).getD j 0 = i.val) ↔
      (target ≤ i.val ∧ i.val - target < 7 ∧ M.testBit (i.val - target) = true) := by
    constructor
    · rintro ⟨j, hj, hb, he⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj] at he
      simp at he
      refine ⟨by omega, by omega, ?_⟩
      rw [show i.val - target = j by omega]; exact hb
    · rintro ⟨h1, h2, h3⟩
      refine ⟨i.val - target, h2, h3, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h2]
      simp; omega
  by_cases h : ∃ j, j < 7 ∧ M.testBit j = true ∧ ((List.range 7).map (target + ·)).getD j 0 = i.val
  · rw [if_pos h]
    obtain ⟨h1, h2, h3⟩ := hiff.mp h
    simp [h1, h2, h3]
  · rw [if_neg h]
    have : ¬ (target ≤ i.val ∧ i.val - target < 7 ∧ M.testBit (i.val - target) = true) :=
      fun h' => h (hiff.mpr h')
    by_cases h1 : target ≤ i.val <;> by_cases h2 : i.val - target < 7 <;> simp_all

lemma corrPat_locStep (L : LType) (s : CStep) (key : ℕ) :
    corrPat (locStep L s) key = mPP L.m (if s.zsec then (0, (lookupT key s.table % 128) * 2 ^ s.target)
      else ((lookupT key s.table % 128) * 2 ^ s.target, 0)) := by
  unfold corrPat
  simp only [locStep]
  split_ifs <;> simp [mPP, blockPat_mask, toPat_zero]

lemma corrAt_locSteps (L : LType) (t x : ℕ) (y : Pat L.m) :
    corrAt (locSteps L) t (toPat L.m x, y) = mPP L.m (mcorr L t x) := by
  unfold corrAt mcorr locSteps
  rw [List.filter_map, List.map_map]
  have hf : ((fun s : GStep => s.tick == t) ∘ locStep L) = fun s : CStep => s.tick == t := by
    funext s; rfl
  rw [hf]
  generalize L.steps.filter (fun s => s.tick == t) = l
  induction l with
  | nil => simp [mPP, toPat_zero]; rfl
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, ih]
    simp only [Function.comp, keyN_locStep, corrPat_locStep]
    split_ifs
    · rw [mPP_step_z]; abel
    · rw [mPP_step_x]; abel

/-- **The bitmask frame is the local corrected frame.** -/
theorem mK_sound (o : Op n1) (ins : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) :
    ∀ t, mPP (ltypeOf o).m (mK (ltypeOf o) ins v0 t) =
      KprocFrom (locCirc o) (locSteps (ltypeOf o)) (fun j => mPP (ltypeOf o).m (ins j))
        (mPP (ltypeOf o).m v0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mK, KprocFrom]
    rw [← ih, tickOps_locCirc, mprop_sound _ _ (fun op hop => ((ok_ops o).2 op (by
      rw [List.getD_eq_getElem?_getD] at hop
      rcases h : (ltypeOf o).tpl[t]? with _ | tk
      · rw [h] at hop; simp at hop
      · rw [h, Option.getD_some] at hop
        exact List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hop⟩)).1)]
    rw [← mPP_xor2]
    set v' := ((mprop ((ltypeOf o).tpl.getD t []) (mK (ltypeOf o) ins v0 t)).1 ^^^ (ins t).1,
      (mprop ((ltypeOf o).tpl.getD t []) (mK (ltypeOf o) ins v0 t)).2 ^^^ (ins t).2)
    rw [show mPP (ltypeOf o).m v' = (toPat (ltypeOf o).m v'.1, toPat (ltypeOf o).m v'.2) from rfl,
      corrAt_locSteps, show (toPat (ltypeOf o).m v'.1, toPat (ltypeOf o).m v'.2) = mPP (ltypeOf o).m v'
      from rfl, ← mPP_xor2]

/-- one tick on bitmasks -/
def mtick (L : LType) (ins : ℕ → ℕ × ℕ) (v : ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  let w := mprop (L.tpl.getD t []) v
  let w' := (w.1 ^^^ (ins t).1, w.2 ^^^ (ins t).2)
  let c := mcorr L t w'.1
  (w'.1 ^^^ c.1, w'.2 ^^^ c.2)

/-- the local corrected frame from tick `a` to tick `a + b`, started from `v` -/
def mKfrom (L : LType) (ins : ℕ → ℕ × ℕ) (v : ℕ × ℕ) (a b : ℕ) : ℕ × ℕ :=
  (List.range' a b).foldl (mtick L ins) v

lemma mK_succ (L : LType) (ins : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) (t : ℕ) :
    mK L ins v0 (t + 1) = mtick L ins (mK L ins v0 t) t := rfl

lemma mK_split (L : LType) (ins : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) (a : ℕ) :
    ∀ b, mK L ins v0 (a + b) = mKfrom L ins (mK L ins v0 a) a b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, mK_succ, ih, mKfrom, mKfrom,
      List.range'_concat, List.foldl_append]
    simp

end Mask

end L2

end Q

end FTQC
