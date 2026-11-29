/-
# Computable propagation on bitmasks, and its agreement with `frame`

Patterns are stored as natural numbers (bit `i` = qubit `i`); `toPat` reads them back.
`stepN` is one step of Pauli propagation with its sign bit, `iterN` a list of steps.

* `toPat_fxN`, `toPat_fzN`, `sgN_eq`: one step agrees with `Op.fx`, `Op.fz`, `Op.sg`.
* `frame_zero_eq`: the frame without insertions is `iterN` over the first `k` locations.
* `propFrom_eq`: a single insertion after location `k` is `iterN` over the later locations.
* `parN`, `dot_toPat`: parities of bitmasks compute dot products.
-/
import Mathlib
import FTQC.Quantum.Shift

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Bitmasks -/

/-- the pattern of a bitmask -/
def toPat (n : ℕ) (m : ℕ) : Pat n := fun i => if m.testBit i.val then 1 else 0

lemma toPat_apply (m : ℕ) (i : Fin n) : toPat n m i = if m.testBit i.val then 1 else 0 := rfl

lemma toPat_xor (a b : ℕ) : toPat n (a ^^^ b) = toPat n a + toPat n b := by
  funext i
  simp only [toPat, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma toPat_pow (q : Fin n) : toPat n (2 ^ q.val) = single q := by
  funext i
  simp only [toPat, Nat.testBit_two_pow, single, Pi.single_apply]
  by_cases h : i = q
  · subst h; simp
  · have : q.val ≠ i.val := fun h' => h (Fin.ext h'.symm)
    simp [this, h]

@[simp] lemma toPat_zero : toPat n 0 = 0 := by funext i; simp [toPat]

/-- set bit `q` of `a` to `v` -/
def setB (a q : ℕ) (v : Bool) : ℕ := if a.testBit q = v then a else a ^^^ 2 ^ q

lemma toPat_setB (a : ℕ) (q : Fin n) (v : Bool) :
    toPat n (setB a q.val v) = Function.update (toPat n a) q (if v then 1 else 0) := by
  funext i
  by_cases hi : i = q
  · subst hi
    rw [Function.update_self]
    unfold setB
    rcases Bool.eq_false_or_eq_true (a.testBit i.val) with h | h <;>
    cases v <;> simp [toPat_apply, h, Nat.testBit_xor]
  · have hne : q.val ≠ i.val := fun h' => hi (Fin.ext h'.symm)
    rw [Function.update_of_ne hi]
    unfold setB
    split_ifs <;> simp [toPat, Nat.testBit_xor, Nat.testBit_two_pow, hne]

lemma toPat_bit (a : ℕ) (q : Fin n) : toPat n a q = if a.testBit q.val then 1 else 0 := rfl

/-! ## One step -/

def Op.fxN : Op n → ℕ → ℕ → ℕ
  | .cx c t, a, _ => if a.testBit c.val then a ^^^ 2 ^ t.val else a
  | .prepX q, a, b => setB a q.val (b.testBit q.val)
  | .measX q, a, b => setB a q.val (b.testBit q.val)
  | _, a, _ => a

def Op.fzN : Op n → ℕ → ℕ → ℕ
  | .cx c t, _, b => if b.testBit t.val then b ^^^ 2 ^ c.val else b
  | .prepX q, a, b => setB b q.val (a.testBit q.val)
  | .measX q, a, b => setB b q.val (a.testBit q.val)
  | _, _, b => b

def Op.sgN : Op n → ℕ → ℕ → Bool
  | .prepX q, a, b => a.testBit q.val && b.testBit q.val
  | .measX q, a, b => a.testBit q.val && b.testBit q.val
  | _, _, _ => false

lemma bit_cases (b : Bool) : (if b then (1 : ZMod 2) else 0) = if b then 1 else 0 := rfl

lemma toPat_fxN (op : Op n) (a b : ℕ) : toPat n (op.fxN a b) = op.fx (toPat n a) (toPat n b) := by
  cases op with
  | cx c t =>
    simp only [Op.fxN, Op.fx, toPat_bit]
    split_ifs with h
    · rw [toPat_xor, toPat_pow, one_smul]
    · rw [zero_smul, add_zero]
  | prepX q => simp only [Op.fxN, Op.fx]; rw [toPat_setB]; rfl
  | measX q => simp only [Op.fxN, Op.fx]; rw [toPat_setB]; rfl
  | _ => rfl

lemma toPat_fzN (op : Op n) (a b : ℕ) : toPat n (op.fzN a b) = op.fz (toPat n a) (toPat n b) := by
  cases op with
  | cx c t =>
    simp only [Op.fzN, Op.fz, toPat_bit]
    split_ifs with h
    · rw [toPat_xor, toPat_pow, one_smul]
    · rw [zero_smul, add_zero]
  | prepX q => simp only [Op.fzN, Op.fz]; rw [toPat_setB]; rfl
  | measX q => simp only [Op.fzN, Op.fz]; rw [toPat_setB]; rfl
  | _ => rfl

/-- a bit as an element of `ZMod 2` -/
def zb (b : Bool) : ZMod 2 := if b then 1 else 0

lemma zb_xor (a b : Bool) : zb (xor a b) = zb a + zb b := by
  cases a <;> cases b <;> decide

lemma sgN_eq (op : Op n) (a b : ℕ) : zb (op.sgN a b) = op.sg (toPat n a) (toPat n b) := by
  cases op with
  | prepX q =>
    simp only [Op.sgN, Op.sg, toPat_bit, zb]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h | h <;>
    rcases Bool.eq_false_or_eq_true (b.testBit q.val) with h' | h' <;> simp [h, h']
  | measX q =>
    simp only [Op.sgN, Op.sg, toPat_bit, zb]
    rcases Bool.eq_false_or_eq_true (a.testBit q.val) with h | h <;>
    rcases Bool.eq_false_or_eq_true (b.testBit q.val) with h' | h' <;> simp [h, h']
  | _ => rfl

/-- one step on bitmasks: X part, Z part, sign -/
def stepN (st : ℕ × ℕ × Bool) (op : Op n) : ℕ × ℕ × Bool :=
  (op.fxN st.1 st.2.1, op.fzN st.1 st.2.1, xor st.2.2 (op.sgN st.1 st.2.1))

/-- a list of steps -/
def iterN (ops : List (Op n)) (st : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := ops.foldl stepN st

/-- the patterns of a state -/
def toPP (st : ℕ × ℕ × Bool) : Pat n × Pat n := (toPat n st.1, toPat n st.2.1)

lemma fwd_toPP (op : Op n) (st : ℕ × ℕ × Bool) :
    op.fwd (toPP st) = toPP (stepN st op) := by
  simp [Op.fwd, toPP, stepN, toPat_fxN, toPat_fzN]

/-! ## Frames as iterations -/

lemma frame_zero_eq (C : Circuit n) (a0 b0 : ℕ) (k : ℕ) (hk : k ≤ C.locs.length) :
    frame C (fun _ => 0) (toPat n a0, toPat n b0) k = toPP (iterN (C.locs.take k) (a0, b0, false)) ∧
    phase C (fun _ => 0) (toPat n a0, toPat n b0) k = zb (iterN (C.locs.take k) (a0, b0, false)).2.2 := by
  induction k with
  | zero => simp [frame, phase, iterN, toPP, zb]
  | succ k ih =>
    have hlt : k < C.locs.length := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have htake : C.locs.take (k + 1) = C.locs.take k ++ [C.locs.get ⟨k, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    simp only [frame, phase, hlt, dif_pos, ih1, ih2, htake, iterN, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · simp only [Pi.zero_apply, zero_add]; exact fwd_toPP _ _
    · simp only [Pi.zero_apply, Prod.snd_zero, dot_zero_left, add_zero, stepN, zb_xor]
      rw [sgN_eq]; rfl

lemma frame_single_before (C : Circuit n) (k : ℕ) (v : Pat n × Pat n) (j : ℕ) (hj : j ≤ k) :
    frame C (fun i => if i = k then v else 0) 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [frame]
    split_ifs with h h2
    · omega
    · rw [ih (by omega), Op.fwd_zero, add_zero]
    · exact ih (by omega)

lemma frame_single_after (C : Circuit n) (k : ℕ) (hk : k < C.locs.length) (a b : ℕ) (j : ℕ)
    (hj : k + 1 + j ≤ C.locs.length) :
    frame C (fun i => if i = k then (toPat n a, toPat n b) else 0) 0 (k + 1 + j) =
      toPP (iterN ((C.locs.drop (k + 1)).take j) (a, b, false)) := by
  induction j with
  | zero =>
    simp only [add_zero, frame, hk, dif_pos, if_true]
    rw [frame_single_before C k _ k le_rfl, Op.fwd_zero, add_zero]
    simp [iterN, toPP]
  | succ j ih =>
    have hlt : k + 1 + j < C.locs.length := by omega
    have e : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
    rw [e]
    simp only [frame, hlt, dif_pos]
    rw [if_neg (by omega), zero_add, ih (by omega), fwd_toPP]
    have hd : j < (C.locs.drop (k + 1)).length := by simp; omega
    have htake : (C.locs.drop (k + 1)).take (j + 1) =
        (C.locs.drop (k + 1)).take j ++ [(C.locs.drop (k + 1)).get ⟨j, hd⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hd]; rfl
    rw [htake]
    simp only [iterN, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 2
    simp [List.getElem_drop]

lemma propFrom_eq (C : Circuit n) (k : ℕ) (hk : k < C.locs.length) (a b : ℕ) :
    propFrom C k (toPat n a, toPat n b) = toPP (iterN (C.locs.drop (k + 1)) (a, b, false)) := by
  have := frame_single_after C k hk a b (C.locs.length - (k + 1)) (by omega)
  rw [show k + 1 + (C.locs.length - (k + 1)) = C.locs.length by omega] at this
  unfold propFrom
  rw [this, List.take_of_length_le (by simp)]

/-! ## Parities -/

/-- the parity of the first `n` bits -/
def parN (n m : ℕ) : Bool := (List.range n).foldl (fun acc i => xor acc (m.testBit i)) false

lemma parN_succ (n m : ℕ) : parN (n + 1) m = xor (parN n m) (m.testBit n) := by
  simp [parN, List.range_succ, List.foldl_append]

lemma dot_toPat (w u : ℕ) : dot (toPat n w) (toPat n u) = zb (parN n (w &&& u)) := by
  induction n with
  | zero => simp [dot, parN, zb]
  | succ n ih =>
    rw [parN_succ, zb_xor, ← ih]
    simp only [dot, Fin.sum_univ_castSucc, toPat, Fin.val_castSucc, Fin.val_last,
      Nat.testBit_and]
    congr 1
    rcases Bool.eq_false_or_eq_true (w.testBit n) with h | h <;>
    rcases Bool.eq_false_or_eq_true (u.testBit n) with h' | h' <;> simp [zb, h, h']

end Q

end FTQC
