/-
# Level 2: certifying many detectors at once

`dets2OK C rows` builds the transposed family of the rows (bit `j` of qubit `q` set when `q`
is in row `j`), pushes it backwards through the circuit to obtain the certificates, checks they
are pure Z type, and pushes them forward again, checking that every row comes back with sign
`+`. `dets2OK_sound`: then every row is a detector of the ideal run.
-/
import FTQC.Level2.Transpose
import FTQC.Level2.FastValid
import FTQC.Quantum.Decoder

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

/-- the empty trie -/
def bt0 : BT := BT.ofFun dep fun _ => (0, 0)

/-- add row `j` (a list of qubits) to the Z masks -/
def addRow (t : BT) (r : List ℕ) (j : ℕ) : BT :=
  r.foldl (fun t q => let v := BT.get dep t q; BT.set dep t q (v.1, v.2 ||| 2 ^ j)) t

/-- the transposed family of the rows -/
def buildT (rows : List (List ℕ)) : BT :=
  rows.zipIdx.foldl (fun t p => addRow t p.1 p.2) bt0

/-- the operations of a circuit, without idles -/
def opsOf (C : Circuit N) : List (Op N) := C.ticks.flatten

/-- the check -/
def dets2OK (C : Circuit N) (rows : List (List ℕ)) : Bool :=
  let T := buildT rows
  let Fs := titer (opsOf C).reverse ⟨T, 0⟩
  let R := titer (opsOf C) ⟨Fs.t, 0⟩
  decide (N ≤ 2 ^ dep) && (rows.all fun r => r.all fun q => decide (q < 2 ^ dep)) &&
  (List.range N).all (fun q => (BT.get dep Fs.t q).1 == 0 && BT.get dep R.t q == BT.get dep T q) &&
  R.s == 0

/-! ## The trie of the rows -/

lemma addRow_shaped (t : BT) (ht : BT.Shaped dep t) (r : List ℕ) (j : ℕ) :
    BT.Shaped dep (addRow t r j) := by
  induction r generalizing t with
  | nil => exact ht
  | cons q r ih => exact ih _ (BT.set_shaped _ _ ht _ _)

lemma addRow_get (t : BT) (ht : BT.Shaped dep t) (r : List ℕ) (hr : ∀ q ∈ r, q < 2 ^ dep) (j : ℕ)
    (q : ℕ) (hq : q < 2 ^ dep) :
    BT.get dep (addRow t r j) q =
      if q ∈ r then ((BT.get dep t q).1, (BT.get dep t q).2 ||| 2 ^ j) else BT.get dep t q := by
  induction r generalizing t with
  | nil => simp [addRow]
  | cons a r ih =>
    simp only [addRow, List.foldl_cons] at ih ⊢
    rw [ih _ (BT.set_shaped _ _ ht _ _) (fun q h => hr q (by simp [h])),
      BT.get_set _ _ ht _ _ (hr a (by simp)) hq]
    by_cases h1 : a = q
    · subst h1; by_cases h2 : a ∈ r <;> simp [h2, Nat.or_assoc]
    · by_cases h2 : q ∈ r <;> simp [h1, h2, Ne.symm h1]

lemma buildT_aux (rows : List (List ℕ)) (hr : ∀ r ∈ rows, ∀ q ∈ r, q < 2 ^ dep) (t : BT)
    (ht : BT.Shaped dep t) (j0 : ℕ) :
    BT.Shaped dep ((rows.zipIdx j0).foldl (fun t p => addRow t p.1 p.2) t) ∧
    ∀ q < 2 ^ dep, ∀ j,
      (BT.get dep ((rows.zipIdx j0).foldl (fun t p => addRow t p.1 p.2) t) q).1 =
        (BT.get dep t q).1 ∧
      ((BT.get dep ((rows.zipIdx j0).foldl (fun t p => addRow t p.1 p.2) t) q).2.testBit j = true ↔
        ((BT.get dep t q).2.testBit j = true ∨ ∃ p ∈ rows.zipIdx j0, p.2 = j ∧ q ∈ p.1)) := by
  induction rows generalizing t j0 with
  | nil => exact ⟨ht, fun q _ j => ⟨rfl, by simp⟩⟩
  | cons r rows ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    have hr' : ∀ r' ∈ rows, ∀ q ∈ r', q < 2 ^ dep := fun r' h => hr r' (by simp [h])
    obtain ⟨i1, i2⟩ := ih hr' _ (addRow_shaped t ht r j0) (j0 + 1)
    refine ⟨i1, fun q hq j => ⟨?_, ?_⟩⟩
    · rw [(i2 q hq j).1, addRow_get t ht r (hr r (by simp)) j0 q hq]; split_ifs <;> rfl
    · rw [(i2 q hq j).2, addRow_get t ht r (hr r (by simp)) j0 q hq]
      simp only [List.mem_cons, exists_eq_or_imp]
      by_cases hqr : q ∈ r
      · simp only [hqr, if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq, and_true]
        tauto
      · simp only [hqr, if_false, and_false, false_or]

theorem buildT_get (rows : List (List ℕ)) (hr : ∀ r ∈ rows, ∀ q ∈ r, q < 2 ^ dep) (q : ℕ)
    (hq : q < 2 ^ dep) (j : ℕ) :
    (BT.get dep (buildT rows) q).1 = 0 ∧
    ((BT.get dep (buildT rows) q).2.testBit j = true ↔ ∃ h : j < rows.length, q ∈ rows[j]) := by
  obtain ⟨_, h2⟩ := buildT_aux rows hr bt0 (BT.ofFun_shaped _ _) 0
  have e0 : BT.get dep bt0 q = (0, 0) := BT.get_ofFun _ _ _ hq
  refine ⟨by rw [buildT, (h2 q hq j).1, e0], ?_⟩
  rw [buildT, (h2 q hq j).2, e0]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨x, i⟩, hp, rfl, hm⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp
    simp only [List.getElem?_eq_some_iff] at hp
    obtain ⟨h, rfl⟩ := hp
    exact ⟨h, hm⟩
  · rintro ⟨h, hm⟩
    refine ⟨(rows[j], j), ?_, rfl, hm⟩
    rw [List.mem_zipIdx_iff_getElem?]; simp [h]

lemma buildT_shaped (rows : List (List ℕ)) (hr : ∀ r ∈ rows, ∀ q ∈ r, q < 2 ^ dep) :
    BT.Shaped dep (buildT rows) := (buildT_aux rows hr bt0 (BT.ofFun_shaped _ _) 0).1

/-! ## Soundness -/

/-- an idle -/
def isIdleOp : Op N → Bool
  | .idle _ => true
  | _ => false

lemma titer_filter (L : List (Op N)) (F : TF) :
    titer L F = titer (L.filter fun op => !isIdleOp op) F := by
  induction L generalizing F with
  | nil => rfl
  | cons op L ih =>
    cases op <;> simp only [titer, List.foldl_cons, List.filter_cons, isIdleOp] at ih ⊢ <;>
      first | exact ih _ | (simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact ih _)

lemma locs_filter (C : Circuit N) :
    C.locs.filter (fun op => !isIdleOp op) = (opsOf C).filter (fun op => !isIdleOp op) := by
  simp only [Circuit.locs, opsOf, List.filter_flatten, List.map_map]
  have hid : ∀ k (tk : List (Op N)), (C.idles k tk).filter (fun op => !isIdleOp op) = [] := by
    intro k tk
    simp only [Circuit.idles, List.filter_map]
    simp [Function.comp_def, isIdleOp]
  have : (fun p : List (Op N) × ℕ => (p.1 ++ C.idles p.2 p.1).filter (fun op => !isIdleOp op)) =
      (fun p : List (Op N) × ℕ => p.1.filter (fun op => !isIdleOp op)) := by
    funext p; rw [List.filter_append, hid, List.append_nil]
  simp only [Function.comp_def] at this ⊢
  rw [this]
  congr 1
  rw [show (fun p : List (Op N) × ℕ => p.1.filter (fun op => !isIdleOp op)) =
    (fun tk => tk.filter (fun op => !isIdleOp op)) ∘ Prod.fst from rfl, ← List.map_map,
    List.zipIdx_map_fst]

/-- the pattern of a row -/
def rowP (r : List ℕ) : Pat N := fun q => if q.val ∈ r then 1 else 0

/-- the backward pass: the certificates -/
def certsT (C : Circuit N) (rows : List (List ℕ)) : TF := titer (opsOf C).reverse ⟨buildT rows, 0⟩

/-- the forward pass from the certificates -/
def fwdT (C : Circuit N) (rows : List (List ℕ)) : TF := titer (opsOf C) ⟨(certsT C rows).t, 0⟩

/-- the soundness of the detector check, from its parts (each decided separately) -/
theorem dets2_sound (C : Circuit N) (hC : CXOk C)
    (rows : List (List ℕ)) (hN : N ≤ 2 ^ dep) (hrow : ∀ r ∈ rows, ∀ q ∈ r, q < 2 ^ dep)
    (hX : ∀ q < N, (BT.get dep (certsT C rows).t q).1 = 0)
    (hRT : ∀ q < N, BT.get dep (fwdT C rows).t q = BT.get dep (buildT rows) q)
    (hs : (fwdT C rows).s = 0)
    (j : ℕ) (hj : j < rows.length)
    {E : Type*} [Fintype E] (e0 : E → ℂ) (r : Pat N) (e : E)
    (hne : irun C (init e0) C.locs.length r e ≠ 0) : dot (rowP rows[j]) r = 0 := by
  have hq : ∀ q < N, (BT.get dep (certsT C rows).t q).1 = 0 ∧
      BT.get dep (fwdT C rows).t q = BT.get dep (buildT rows) q := fun q h => ⟨hX q h, hRT q h⟩
  set Fs := certsT C rows
  set R := fwdT C rows
  have hTsh : BT.Shaped dep (buildT rows) := buildT_shaped rows hrow
  have hokT : TF.Ok N ⟨buildT rows, 0⟩ := ⟨hTsh, hN⟩
  have hokL : ∀ (L : List (Op N)) (F : TF), F.Ok N → (titer L F).Ok N := by
    intro L
    induction L with
    | nil => intro F hF; exact hF
    | cons op L ih => intro F hF; exact ih _ (tstep_ok F hF op)
  have hokF : TF.Ok N ⟨Fs.t, 0⟩ := ⟨(hokL _ _ hokT).1, hN⟩
  -- the forward pass over the locations is `R`
  have hR : titer C.locs ⟨Fs.t, 0⟩ = R := by
    rw [titer_filter, locs_filter, ← titer_filter]; rfl
  obtain ⟨f1, f2, _⟩ := titer_frame C hC ⟨Fs.t, 0⟩ hokF j C.locs.length le_rfl
  rw [List.take_of_length_le le_rfl, hR] at f1 f2
  have hkey : ∀ q : Fin N, q.val < 2 ^ dep := fun q => lt_of_lt_of_le q.isLt hN
  -- the start is pure Z type
  have hstart : rowPat N ⟨Fs.t, 0⟩ j =
      (0, fun q => zb ((BT.get dep Fs.t q.val).2.testBit j)) := by
    refine Prod.ext ?_ rfl
    funext q
    simp only [rowPat, Pi.zero_apply, (hq q.val q.isLt).1, Nat.zero_testBit]; rfl
  -- the end is the row
  have hend : rowPat N R j = (0, rowP rows[j]) := by
    refine Prod.ext ?_ ?_ <;> funext q
    · simp only [rowPat, Pi.zero_apply, (hq q.val q.isLt).2, (buildT_get rows hrow q.val (hkey q) j).1,
        Nat.zero_testBit]; rfl
    · simp only [rowPat, (hq q.val q.isLt).2, rowP]
      have := (buildT_get rows hrow q.val (hkey q) j).2
      by_cases hm : q.val ∈ rows[j]
      · rw [this.mpr ⟨hj, hm⟩, if_pos hm]; rfl
      · have : (BT.get dep (buildT rows) q.val).2.testBit j = false := by
          cases hb : (BT.get dep (buildT rows) q.val).2.testBit j
          · rfl
          · exact absurd (this.mp hb).2 hm
        rw [this, if_neg hm]; rfl
  rw [hstart] at f1 f2
  rw [hend] at f1
  have hph : phase C (fun _ => 0) (0, fun q => zb ((BT.get dep Fs.t q.val).2.testBit j))
      C.locs.length = 0 := by
    rw [hs] at f2; simp only [Nat.zero_testBit] at f2
    have : zb false = 0 := rfl
    rw [this, zero_add] at f2; exact f2.symm
  exact detector C hC _ (rowP rows[j]) f1.symm hph e0 r e hne

lemma mem_locs (C : Circuit N) (op : Op N) (h : op ∈ C.locs) : op ∈ opsOf C ∨ isIdleOp op = true := by
  simp only [Circuit.locs, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨tk, k⟩, hp, rfl⟩, hop⟩ := h
  rcases List.mem_append.mp hop with h1 | h1
  · left
    simp only [opsOf, List.mem_flatten]
    exact ⟨tk, List.fst_mem_of_mem_zipIdx hp, h1⟩
  · right
    simp only [Circuit.idles, List.mem_map] at h1
    obtain ⟨q, _, rfl⟩ := h1; rfl

theorem cxok_of_ops (C : Circuit N) (h : cxOK (opsOf C) = true) : CXOk C := by
  intro op hop c t hct
  rcases mem_locs C op hop with h1 | h1
  · unfold cxOK at h
    rw [List.all_eq_true] at h
    have := h op h1
    subst hct; simpa using this
  · subst hct; simp [isIdleOp] at h1

theorem cxok_of_ticks (C : Circuit N) (h : (C.ticks.all fun tk => cxOK tk) = true) : CXOk C := by
  apply cxok_of_ops
  unfold cxOK opsOf
  rw [List.all_eq_true]
  intro op hop
  simp only [List.mem_flatten] at hop
  obtain ⟨tk, htk, hop⟩ := hop
  rw [List.all_eq_true] at h
  have := h tk htk
  unfold cxOK at this
  rw [List.all_eq_true] at this
  exact this op hop

end L2

end Q

end FTQC
