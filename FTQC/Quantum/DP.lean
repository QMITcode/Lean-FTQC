/-
# The single-fault check by dynamic programming

`detBits rows r`: the detector values of a record (bit `j` = parity of `r` over row `j`).
A backward pass over the locations keeps, for every qubit `q`, the detector values of the final
record flip of `X_q` and of `Z_q` inserted after the current location (`dpStep`, from the
propagation rules). At each location the decoder is evaluated on the detector values of every
Pauli on the location's qubits (`effList`, XORs of the kept values).

* `chkF_sound`: if the pass accepts, every single-location Pauli fault decodes to `ans`.
* `ft_of_checks`: the level-one theorem from the finite checks: `FaultTolerant` with the bound
  `C(N, 2) p²`.
-/
import Mathlib
import FTQC.Quantum.Single

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Detector bits -/

/-- the detector values of a record: bit `j` is the parity of `r` over row `j` -/
def detBits (rows : List ℕ) (r : Pat n) : ℕ :=
  rows.foldr (fun w acc => Nat.bit (decide (dot (toPat n w) r = 1)) acc) 0

lemma decide_add (x y : ZMod 2) : decide (x + y = 1) = bne (decide (x = 1)) (decide (y = 1)) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> decide

lemma detBits_add (rows : List ℕ) (u v : Pat n) :
    detBits rows (u + v) = detBits rows u ^^^ detBits rows v := by
  induction rows with
  | nil => simp [detBits]
  | cons w ws ih =>
    simp only [detBits, List.foldr_cons] at ih ⊢
    rw [Nat.xor_bit, ← ih, dot_add_right, decide_add]

lemma detBits_zero (rows : List ℕ) : detBits rows (0 : Pat n) = 0 := by
  induction rows with
  | nil => rfl
  | cons w ws ih =>
    simp only [detBits, List.foldr_cons] at ih ⊢
    rw [ih, dot_zero_right]; rfl

lemma detBits_congr (rows : List ℕ) (r r' : Pat n)
    (h : ∀ w ∈ rows, dot (toPat n w) r = dot (toPat n w) r') : detBits rows r = detBits rows r' := by
  induction rows with
  | nil => rfl
  | cons w ws ih =>
    simp only [detBits, List.foldr_cons] at ih ⊢
    rw [h w (by simp), ih (fun w' hw' => h w' (by simp [hw']))]

/-- the detector values of `X_q` at the end -/
def colN (rows : List ℕ) (q : ℕ) : ℕ := rows.foldr (fun w acc => Nat.bit (w.testBit q) acc) 0

lemma colN_eq (rows : List ℕ) (q : Fin n) : colN rows q.val = detBits rows (single q) := by
  induction rows with
  | nil => rfl
  | cons w ws ih =>
    simp only [colN, detBits, List.foldr_cons] at ih ⊢
    rw [ih, dot_single_right, toPat_apply]
    cases w.testBit q.val <;> simp

/-! ## Propagation as a fold -/

/-- push a Pauli through a list of operations -/
def propPat (ops : List (Op n)) (v : Pat n × Pat n) : Pat n × Pat n :=
  ops.foldl (fun v op => op.fwd v) v

lemma propPat_add (ops : List (Op n)) (v v' : Pat n × Pat n) :
    propPat ops (v + v') = propPat ops v + propPat ops v' := by
  induction ops generalizing v v' with
  | nil => rfl
  | cons op ops ih => simp only [propPat, List.foldl_cons] at ih ⊢; rw [Op.fwd_add, ih]

lemma frame_single_after' (C : Circuit n) (k : ℕ) (hk : k < C.locs.length) (v : Pat n × Pat n)
    (j : ℕ) (hj : k + 1 + j ≤ C.locs.length) :
    frame C (fun i => if i = k then v else 0) 0 (k + 1 + j) =
      propPat ((C.locs.drop (k + 1)).take j) v := by
  induction j with
  | zero =>
    simp only [add_zero, frame, hk, dif_pos, if_true]
    rw [frame_single_before C k _ k le_rfl, Op.fwd_zero, add_zero]
    simp [propPat]
  | succ j ih =>
    have hlt : k + 1 + j < C.locs.length := by omega
    rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
    simp only [frame, hlt, dif_pos]
    rw [if_neg (by omega), zero_add, ih (by omega)]
    have hd : j < (C.locs.drop (k + 1)).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hd]
    simp only [propPat, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    simp [List.getElem_drop]

lemma propFrom_eq_pat (C : Circuit n) (k : ℕ) (hk : k < C.locs.length) (v : Pat n × Pat n) :
    propFrom C k v = propPat (C.locs.drop (k + 1)) v := by
  have := frame_single_after' C k hk v (C.locs.length - (k + 1)) (by omega)
  rw [show k + 1 + (C.locs.length - (k + 1)) = C.locs.length by omega] at this
  unfold propFrom
  rw [this, List.take_of_length_le (by simp)]

/-! ## The backward pass -/

/-- the kept values: X effects and Z effects, indexed by qubit -/
abbrev DSt := List ℕ × List ℕ

/-- entry `i` of a list (default `0`) -/
def gd (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

lemma gd_set (l : List ℕ) (i j x : ℕ) (hi : i < l.length) :
    gd (l.set i x) j = if i = j then x else gd l j := by
  unfold gd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 <;> simp_all

def dpInit (n : ℕ) (rows : List ℕ) : DSt :=
  ((List.range n).map fun q => colN rows q, List.replicate n 0)

/-- from "after `op`" to "before `op`" -/
def dpStep (op : Op n) (st : DSt) : DSt :=
  match op with
  | .cx c t => (st.1.set c.val (gd st.1 c.val ^^^ gd st.1 t.val),
                st.2.set t.val (gd st.2 t.val ^^^ gd st.2 c.val))
  | .prepX q => (st.1.set q.val (gd st.2 q.val), st.2.set q.val (gd st.1 q.val))
  | .measX q => (st.1.set q.val (gd st.2 q.val), st.2.set q.val (gd st.1 q.val))
  | _ => st

/-- the detector values of every Pauli on the qubits `qs` -/
def effList (st : DSt) : List (Fin n) → List ℕ
  | [] => [0]
  | q :: qs => (effList st qs).flatMap fun e =>
      [e, e ^^^ gd st.1 q.val, e ^^^ gd st.2 q.val, e ^^^ gd st.1 q.val ^^^ gd st.2 q.val]

/-- the pass: accepts iff the decoder returns `ans` on every single-location fault -/
def chkF (n : ℕ) (rows : List ℕ) (G : ℕ → ℕ) (ans : ℕ) : List (Op n) → Bool × DSt
  | [] => (true, dpInit n rows)
  | op :: rest =>
    let r := chkF n rows G ans rest
    (r.1 && (effList r.2 op.qubits).all (fun e => G e == ans), dpStep op r.2)

/-- the invariant of the pass after the suffix `ops` -/
def Inv (rows : List ℕ) (ops : List (Op n)) (st : DSt) : Prop :=
  st.1.length = n ∧ st.2.length = n ∧ ∀ q : Fin n,
    gd st.1 q.val = detBits rows (propPat ops (single q, 0)).1 ∧
    gd st.2 q.val = detBits rows (propPat ops (0, single q)).1

lemma inv_init (rows : List ℕ) : Inv rows ([] : List (Op n)) (dpInit n rows) := by
  refine ⟨by simp [dpInit], by simp [dpInit], fun q => ⟨?_, ?_⟩⟩
  · simp only [dpInit, gd, propPat, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt]
    simp [colN_eq]
  · simp only [dpInit, gd, propPat, List.foldl_nil]
    rw [detBits_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

lemma single_ne {q p : Fin n} (h : q ≠ p) : single q p = 0 := by
  simp [single, Pi.single_apply, Ne.symm h]

lemma fwdH_X (q r : Fin n) :
    (Op.prepX r).fwd (single q, 0) = if q = r then (0, single r) else (single q, 0) := by
  simp only [Op.fwd, Op.fx, Op.fz]
  split_ifs with h
  · subst h
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = q
    · subst hi; simp
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
    · subst hi; simp [single]
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
  · refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = r
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]

lemma fwdH_Z (q r : Fin n) :
    (Op.prepX r).fwd (0, single q) = if q = r then (single r, 0) else (0, single q) := by
  simp only [Op.fwd, Op.fx, Op.fz]
  split_ifs with h
  · subst h
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = q
    · subst hi; simp [single]
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
    · subst hi; simp
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
  · refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = r
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]

lemma fwdH_X' (q r : Fin n) :
    (Op.measX r).fwd (single q, 0) = if q = r then (0, single r) else (single q, 0) := fwdH_X q r

lemma fwdH_Z' (q r : Fin n) :
    (Op.measX r).fwd (0, single q) = if q = r then (single r, 0) else (0, single q) := fwdH_Z q r

lemma propPat_cons (op : Op n) (ops : List (Op n)) (v : Pat n × Pat n) :
    propPat (op :: ops) v = propPat ops (op.fwd v) := rfl

lemma inv_step (rows : List ℕ) (op : Op n) (hop : ∀ c t, op = .cx c t → c ≠ t)
    (ops : List (Op n)) (st : DSt) (h : Inv rows ops st) : Inv rows (op :: ops) (dpStep op st) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | cx c t =>
    have hct := hop c t rfl
    refine ⟨by simp [dpStep, h1], by simp [dpStep, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h1]; exact c.isLt), propPat_cons]
      simp only [Op.fwd, Op.fx, Op.fz]
      by_cases hq : c.val = q.val
      · have hq' : c = q := Fin.ext hq
        subst hq'
        rw [if_pos rfl]
        simp only [single, Pi.single_eq_same, one_smul, zero_add, smul_zero, add_zero,
          Pi.zero_apply, zero_smul]
        rw [show ((Pi.single c 1 + Pi.single t 1 : Pat n), (0 : Pat n)) =
          ((Pi.single c 1, 0) : Pat n × Pat n) + (Pi.single t 1, 0) by simp]
        rw [propPat_add, Prod.fst_add, detBits_add, (h3 c).1, (h3 t).1]; rfl
      · rw [if_neg hq]
        have : (single q : Pat n) c = 0 := single_ne (fun h => hq (by rw [h]))
        rw [this, zero_smul, add_zero, Pi.zero_apply, zero_smul, add_zero]
        exact (h3 q).1
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h2]; exact t.isLt), propPat_cons]
      simp only [Op.fwd, Op.fx, Op.fz]
      by_cases hq : t.val = q.val
      · have hq' : t = q := Fin.ext hq
        subst hq'
        rw [if_pos rfl]
        simp only [single, Pi.single_eq_same, one_smul, zero_add, smul_zero, add_zero,
          Pi.zero_apply, zero_smul]
        rw [show ((0 : Pat n), (Pi.single t 1 + Pi.single c 1 : Pat n)) =
          ((0, Pi.single t 1) : Pat n × Pat n) + (0, Pi.single c 1) by simp]
        rw [propPat_add, Prod.fst_add, detBits_add, (h3 t).2, (h3 c).2]; rfl
      · rw [if_neg hq]
        have : (single q : Pat n) t = 0 := single_ne (fun h => hq (by rw [h]))
        rw [this, zero_smul, add_zero, Pi.zero_apply, zero_smul, add_zero]
        exact (h3 q).2
  | prepX r =>
    refine ⟨by simp [dpStep, h1], by simp [dpStep, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h1]; exact r.isLt), propPat_cons, fwdH_X]
      by_cases hq : r = q
      · subst hq; simp [(h3 r).2]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).1
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h2]; exact r.isLt), propPat_cons, fwdH_Z]
      by_cases hq : r = q
      · subst hq; simp [(h3 r).1]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).2
  | measX r =>
    refine ⟨by simp [dpStep, h1], by simp [dpStep, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h1]; exact r.isLt), propPat_cons, fwdH_X']
      by_cases hq : r = q
      · subst hq; simp [(h3 r).2]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).1
    · simp only [dpStep]
      rw [gd_set _ _ _ _ (by rw [h2]; exact r.isLt), propPat_cons, fwdH_Z']
      by_cases hq : r = q
      · subst hq; simp [(h3 r).1]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).2
  | prepZ r => exact ⟨h1, h2, fun q => h3 q⟩
  | idle r => exact ⟨h1, h2, fun q => h3 q⟩
  | measZ r => exact ⟨h1, h2, fun q => h3 q⟩

lemma inv_chkF (rows : List ℕ) (G : ℕ → ℕ) (ans : ℕ) (ops : List (Op n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t) :
    Inv rows ops (chkF n rows G ans ops).2 := by
  induction ops with
  | nil => exact inv_init rows
  | cons op ops ih =>
    exact inv_step rows op (hops op (by simp)) ops _
      (ih (fun op' h' => hops op' (by simp [h'])))

lemma effList_complete (rows : List ℕ) (ops : List (Op n)) (st : DSt) (hI : Inv rows ops st)
    (qs : List (Fin n)) (a b : Pat n) (ha : ∀ i, i ∉ qs → a i = 0) (hb : ∀ i, i ∉ qs → b i = 0) :
    detBits rows (propPat ops (a, b)).1 ∈ effList st qs := by
  induction qs generalizing a b with
  | nil =>
    have : a = 0 := funext fun i => ha i (by simp)
    have : b = 0 := funext fun i => hb i (by simp)
    subst a b
    simp only [effList, List.mem_singleton]
    rw [show ((0 : Pat n), (0 : Pat n)) = (0 : Pat n × Pat n) from rfl]
    have := propPat_add ops 0 0
    simp only [add_zero] at this
    have h0 : propPat ops 0 = 0 := by
      have h2 : propPat ops 0 + propPat ops 0 = 0 := by ext i <;> simp [z2_add_self]
      rw [← this] at h2; exact h2
    rw [h0]; exact detBits_zero rows
  | cons q qs ih =>
    set a' := Function.update a q 0
    set b' := Function.update b q 0
    have ha' : ∀ i, i ∉ qs → a' i = 0 := by
      intro i hi; by_cases hiq : i = q
      · subst hiq; simp [a']
      · simp only [a', Function.update_of_ne hiq]; exact ha i (by simp [hiq, hi])
    have hb' : ∀ i, i ∉ qs → b' i = 0 := by
      intro i hi; by_cases hiq : i = q
      · subst hiq; simp [b']
      · simp only [b', Function.update_of_ne hiq]; exact hb i (by simp [hiq, hi])
    have hrest := ih a' b' ha' hb'
    have hsplit : ((a, b) : Pat n × Pat n) = (a', b') + ((a q • single q, 0) + (0, b q • single q)) := by
      ext i
      · by_cases hi : i = q
        · subst hi; simp [a', single]
        · simp [a', Function.update_of_ne hi, single, Pi.single_apply, hi]
      · by_cases hi : i = q
        · subst hi; simp [b', single]
        · simp [b', Function.update_of_ne hi, single, Pi.single_apply, hi]
    rw [hsplit, propPat_add, propPat_add, Prod.fst_add, Prod.fst_add, detBits_add, detBits_add]
    obtain ⟨_, _, h3⟩ := hI
    have hx : detBits rows (propPat ops (a q • single q, 0)).1 =
        if a q = 1 then gd st.1 q.val else 0 := by
      rcases z2_cases (a q) with h | h <;> rw [h]
      · simp only [zero_smul]
        rw [show ((0 : Pat n), (0 : Pat n)) = (0 : Pat n × Pat n) from rfl]
        have h2 : propPat ops 0 = 0 := by
          have := propPat_add ops 0 0
          simp only [add_zero] at this
          have h2 : propPat ops 0 + propPat ops 0 = 0 := by ext i <;> simp [z2_add_self]
          rw [← this] at h2; exact h2
        rw [h2]; simp [detBits_zero]
      · simp [(h3 q).1]
    have hz : detBits rows (propPat ops (0, b q • single q)).1 =
        if b q = 1 then gd st.2 q.val else 0 := by
      rcases z2_cases (b q) with h | h <;> rw [h]
      · simp only [zero_smul]
        rw [show ((0 : Pat n), (0 : Pat n)) = (0 : Pat n × Pat n) from rfl]
        have h2 : propPat ops 0 = 0 := by
          have := propPat_add ops 0 0
          simp only [add_zero] at this
          have h2 : propPat ops 0 + propPat ops 0 = 0 := by ext i <;> simp [z2_add_self]
          rw [← this] at h2; exact h2
        rw [h2]; simp [detBits_zero]
      · simp [(h3 q).2]
    rw [hx, hz]
    simp only [effList, List.mem_flatMap]
    refine ⟨_, hrest, ?_⟩
    rcases z2_cases (a q) with h1 | h1 <;> rcases z2_cases (b q) with h2 | h2 <;>
      simp [h1, h2, Nat.xor_assoc]

theorem chkF_sound (rows : List ℕ) (G : ℕ → ℕ) (ans : ℕ) (ops : List (Op n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t) (h : (chkF n rows G ans ops).1 = true)
    (i : ℕ) (hi : i < ops.length) (a b : Pat n)
    (ha : ∀ j, j ∉ (ops.get ⟨i, hi⟩).qubits → a j = 0)
    (hb : ∀ j, j ∉ (ops.get ⟨i, hi⟩).qubits → b j = 0) :
    G (detBits rows (propPat (ops.drop (i + 1)) (a, b)).1) = ans := by
  induction ops generalizing i with
  | nil => simp at hi
  | cons op ops ih =>
    simp only [chkF, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      exact h2 _ (effList_complete rows ops _ (inv_chkF rows G ans ops
        (fun op' h' => hops op' (by simp [h']))) op.qubits a b ha hb)
    | succ i =>
      exact ih (fun op' h' => hops op' (by simp [h'])) h1 i (by simpa using hi) ha hb

/-! ## The level-one theorem -/

/-- the decoder: `G` applied to the detector values -/
def decoderB (rows : List ℕ) (G : ℕ → ℕ) : Pat n → ℕ := fun r => G (detBits rows r)

theorem good_single' (C : Circuit n) (hC : CXOk C) (rows certs : List ℕ) (G : ℕ → ℕ) (ans : ℕ)
    (hdet : detsOK C.locs rows certs = true) (hs : (chkF n rows G ans C.locs).1 = true)
    (h0 : G 0 = ans)
    (F : Finset (Loc C)) (hF : F.card ≤ 1) (σ : ℕ → Pat n × Pat n) (hσ : Allowed C F σ)
    (r : Pat n) (hr : prun C σ init0 C.locs.length r () ≠ 0) :
    G (detBits rows r) = ans := by
  have hsupp := support_shift C hC σ init0 C.locs.length r () hr
  set U := (frame C σ 0 C.locs.length).1
  have hdv : detBits rows r = detBits rows U := by
    apply detBits_congr
    intro w hw
    have h0 := detsOK_sound C hC rows certs hdet w hw (r + U) hsupp
    rw [dot_add_right] at h0
    have := congrArg (· + dot (toPat n w) U) h0
    simp only [add_assoc] at this
    rw [z2_add_self, add_zero, zero_add] at this
    exact this
  rw [hdv]
  by_cases hFe : F = ∅
  · have hσ0 : σ = fun _ => 0 := by
      funext j
      by_cases hjl : j < C.locs.length
      · exact (hσ j).1 hjl (by simp [hFe])
      · exact (hσ j).2.1 (by omega)
    have hU : U = 0 := by simp only [U]; rw [hσ0, frame_zero_zero]; rfl
    rw [hU, detBits_zero]; exact h0
  obtain ⟨ℓ, hℓF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
  have hℓ : F ⊆ {ℓ} := fun x hx => by
    rw [Finset.mem_singleton]; exact Finset.card_le_one.mp hF x hx ℓ hℓF
  obtain ⟨k, hk⟩ := ℓ
  have hσeq : σ = fun j => if j = k then σ k else 0 := by
    funext j
    by_cases hj : j = k
    · simp [hj]
    · rw [if_neg hj]
      by_cases hjl : j < C.locs.length
      · apply (hσ j).1 hjl
        intro hmem
        have := hℓ hmem
        simp only [Finset.mem_singleton, Fin.mk.injEq] at this
        exact hj this
      · exact (hσ j).2.1 (by omega)
  obtain ⟨hs1, hs2⟩ := (hσ k).2.2 hk
  have hU : U = (propPat (C.locs.drop (k + 1)) (σ k)).1 := by
    simp only [U]
    rw [hσeq]
    have := propFrom_eq_pat C k hk (σ k)
    unfold propFrom at this
    rw [this]; simp
  rw [hU]
  have hops : ∀ op ∈ C.locs, ∀ c t, op = .cx c t → c ≠ t := hC
  exact chkF_sound rows G ans C.locs hops hs k hk (σ k).1 (σ k).2
    (fun j hj => by
      simp only [supported, mem_filter, mem_univ, true_and] at hs1
      exact hs1 j (by simpa using hj))
    (fun j hj => by
      simp only [supported, mem_filter, mem_univ, true_and] at hs2
      exact hs2 j (by simpa using hj))

/-- **Level-one fault tolerance from finite checks.** If the circuit is valid, its detector
rows are certified, the decoder returns `ans` without faults, and the backward pass accepts,
then the circuit with the decoder `G ∘ detBits` is fault tolerant with the bound
`C(N, 2) p²`. -/
theorem ft_of_checks (C : Circuit n) (hV : C.Valid) (hC : CXOk C) (rows certs : List ℕ)
    (G : ℕ → ℕ) (ans : ℕ) (hdet : detsOK C.locs rows certs = true)
    (hs : (chkF n rows G ans C.locs).1 = true) (h0 : G 0 = ans) :
    FaultTolerant C (decoderB rows G) ans (fun p => (C.locs.length.choose 2 : ℝ) * p ^ 2) := by
  refine ⟨hV, fun E _ _ env0 adv P p _ henv hadv hP => ?_⟩
  set Bad : Finset (Finset (Loc C)) := univ.filter fun F => 2 ≤ F.card
  have h1 := failProb_le C hC (decoderB rows G) ans Bad
    (fun F hF σ hσ r hr => good_single' C hC rows certs G ans hdet hs h0 F
      (by simp only [Bad, mem_filter, mem_univ, true_and, not_le] at hF; omega) σ hσ r hr)
    P hP.1 adv hadv env0 henv
  refine h1.trans ?_
  have hcov : CoverAlgebra.Covered Bad (univ.powersetCard 2) := by
    intro F hF
    simp only [Bad, mem_filter, mem_univ, true_and] at hF
    obtain ⟨G', hG, hGc⟩ := Finset.exists_subset_card_eq hF
    exact ⟨G', by simp [Finset.mem_powersetCard, hGc], hG⟩
  refine (CoverAlgebra.L1_cover_bound hP.1 hP.2 hcov).trans (le_of_eq ?_)
  unfold CoverAlgebra.weight CoverAlgebra.wpow
  rw [Finset.sum_congr rfl (fun G' hG => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hG).2])]
  simp [Finset.card_powersetCard]

end Q

end FTQC
