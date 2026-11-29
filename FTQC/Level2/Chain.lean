/-
# Level 2: from records to decoded blocks

* `D2_support`: on a record with nonzero amplitude under a Pauli insertion, `D2` returns what it
  returns on the final frame `U` of the insertion (the record is `U` plus an ideal record, whose
  parities over the certified rows vanish).
* `G2_congr`: `G2` only looks at the oracle on the key rows, the encoded rows and the block
  syndrome rows.
* `recBit`, `val1_eq`: with the true oracle of `U`, the decoded value of a level-1 row is the sum,
  over its blocks, of the decoded logical value of `U + V` on the block.
-/
import FTQC.Level2.Stable

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ}

/-! ## The support -/

theorem D2_support (C : Circuit N) (hC : CXOk C) (gs : List GStep) (n1 : ℕ) (rows1 : List ℕ)
    (G1 : ℕ → ℕ) (R : List (List ℕ))
    (hR : ∀ w ∈ R, ∀ r : Pat N, irun C (init0 : Vec N Unit) C.locs.length r () ≠ 0 →
      dot (rowP w) r = 0)
    (σ : ℕ → Pat N × Pat N) (r : Pat N) (hr : prun C σ init0 C.locs.length r () ≠ 0) :
    D2 C gs n1 rows1 G1 R r = D2 C gs n1 rows1 G1 R (frame C σ 0 C.locs.length).1 := by
  set U := (frame C σ 0 C.locs.length).1
  have hs := support_shift C hC σ init0 C.locs.length r () hr
  have h0 : ∀ w ∈ R, dot (rowP w) (r + U) = 0 := fun w hw => hR w hw _ hs
  have := D2_congr C gs n1 rows1 G1 R U (r + U) h0
  rw [show U + (r + U) = r by rw [add_comm r U, ← add_assoc, pat_add_self, zero_add]] at this
  exact this

/-! ## Congruence of the decoder -/

/-- the rows of block `q` measured by a syndrome row `h` (a 7-bit mask) -/
def synRow (h q : ℕ) : List ℕ := ((List.range 7).filter fun i => h.testBit i).map (7 * q + ·)

lemma blockSyn_congr (o o' : List ℕ → ZMod 2) (V : Pat N) (q : ℕ)
    (h : ∀ hh ∈ hrows, o (synRow hh q) = o' (synRow hh q)) : blockSyn o V q = blockSyn o' V q := by
  have h1 := h 15 (by simp [hrows])
  have h2 := h 54 (by simp [hrows])
  have h3 := h 108 (by simp [hrows])
  simp only [synRow] at h1 h2 h3
  unfold blockSyn
  simp only [hrows, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [h1, h2, h3]

lemma Vproc_congr (C : Circuit N) (gs : List GStep) (o o' : List ℕ → ZMod 2)
    (h : ∀ s ∈ gs, ∀ w ∈ s.keys, o w = o' w) (t : ℕ) : Vproc C gs o t = Vproc C gs o' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Vproc, ih]
    congr 1
    unfold corrO
    congr 1
    refine List.map_congr_left fun s hs => ?_
    simp only [List.mem_filter] at hs
    congr 1
    unfold keyO
    have hk := h s hs.1
    generalize s.keys = l at hk ⊢
    induction l with
    | nil => rfl
    | cons w l ihl =>
      rw [List.foldr_cons, List.foldr_cons, hk w (by simp),
        ihl (fun w' hw' => hk w' (by simp [hw']))]

theorem G2_congr (C : Circuit N) (gs : List GStep) (n1 : ℕ) (rows1 : List ℕ) (G1 : ℕ → ℕ)
    (o o' : List ℕ → ZMod 2)
    (hk : ∀ s ∈ gs, ∀ w ∈ s.keys, o w = o' w)
    (he : ∀ w1 ∈ rows1, o (encRow n1 w1) = o' (encRow n1 w1))
    (hb : ∀ w1 ∈ rows1, ∀ q, w1.testBit q = true → ∀ hh ∈ hrows,
      o (synRow hh q) = o' (synRow hh q)) :
    G2 C gs n1 rows1 G1 o = G2 C gs n1 rows1 G1 o' := by
  unfold G2
  simp only
  rw [Vproc_congr C gs o o' hk]
  congr 1
  set V := (Vproc C gs o' C.ticks.length).1
  have key : ∀ l : List ℕ, (∀ w1 ∈ l, w1 ∈ rows1) →
      l.foldr (fun w acc => Nat.bit (decide (val1 n1 o V w = 1)) acc) 0 =
        l.foldr (fun w acc => Nat.bit (decide (val1 n1 o' V w = 1)) acc) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons w1 l ihl =>
      rw [List.foldr_cons, List.foldr_cons, ihl (fun w h => hl w (by simp [h]))]
      have hw1 := hl w1 (by simp)
      congr 2
      unfold val1
      rw [he w1 hw1]
      congr 1
      congr 1
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_range] at hq
      rw [blockSyn_congr o o' _ q (hb w1 hw1 q hq.2)]
  exact key rows1 (fun w h => h)

/-! ## Blocks as 7-bit masks -/

variable [NeZero N]

/-- the 7-bit mask of a pattern on block `q` -/
def blockbits (x : Pat N) (q : ℕ) : ℕ :=
  ((List.range 7).map fun i => decide (x (Fin.ofNat N (7 * q + i)) = 1)).foldr Nat.bit 0

/-- the decoded logical value of a pattern on block `q` -/
def recBit (x : Pat N) (q : ℕ) : ZMod 2 := zb (Dec (blockbits x q))

lemma testBit_foldr_bit (l : List Bool) (i : ℕ) :
    (l.foldr Nat.bit 0).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    cases i with
    | zero => simp [Nat.testBit_bit_zero]
    | succ i => rw [Nat.testBit_bit_succ, ih]; simp

lemma testBit_blockbits (x : Pat N) (q i : ℕ) (hi : i < 7) :
    (blockbits x q).testBit i = decide (x (Fin.ofNat N (7 * q + i)) = 1) := by
  unfold blockbits
  rw [testBit_foldr_bit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma blockbits_lt (x : Pat N) (q : ℕ) : blockbits x q < 128 := by
  unfold blockbits
  have : ∀ l : List Bool, l.length ≤ 7 → l.foldr Nat.bit 0 < 2 ^ l.length := by
    intro l _
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.foldr_cons, List.length_cons, pow_succ]
      have := ih (by simp at *; omega)
      cases b <;> simp [Nat.bit] <;> omega
  calc _ < 2 ^ ((List.range 7).map fun i => decide (x (Fin.ofNat N (7 * q + i)) = 1)).length :=
        this _ (by simp)
    _ = 128 := by simp

lemma decide_add_xor (a b : ZMod 2) : decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  revert a b; decide

lemma blockbits_add (x y : Pat N) (q : ℕ) :
    blockbits (x + y) q = blockbits x q ^^^ blockbits y q := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 7
  · rw [testBit_blockbits _ _ _ hi, testBit_blockbits _ _ _ hi, testBit_blockbits _ _ _ hi]
    simp only [Pi.add_apply, decide_add_xor]
  · have hb : ∀ z : Pat N, (blockbits z q).testBit i = false := fun z =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (blockbits_lt z q)
        (by calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hb, hb, hb]; rfl

/-! ## Parities of rows on blocks -/

lemma rowP_cons (k : ℕ) (l : List ℕ) (hk : k ∉ l) :
    (rowP (k :: l) : Pat N) = rowP [k] + rowP l := by
  funext p
  simp only [rowP, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Pi.add_apply]
  by_cases h1 : p.val = k
  · have : p.val ∉ l := h1 ▸ hk
    simp [h1, hk]
  · by_cases h2 : p.val ∈ l <;> simp [h1, h2]

lemma dot_rowP (l : List ℕ) (hl : l.Nodup) (hN : ∀ k ∈ l, k < N) (x : Pat N) :
    dot (rowP l) x = (l.map fun k => x (Fin.ofNat N k)).sum := by
  induction l with
  | nil => simp [rowP, dot]
  | cons k l ih =>
    rw [rowP_cons k l (List.nodup_cons.mp hl).1, dot_add_left,
      ih (List.nodup_cons.mp hl).2 (fun k' h => hN k' (by simp [h]))]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    have hk : k < N := hN k (by simp)
    have : (rowP [k] : Pat N) = single (Fin.ofNat N k) := by
      funext p
      simp only [rowP, List.mem_singleton, single, Pi.single_apply]
      by_cases h : p = Fin.ofNat N k
      · subst h; simp [Nat.mod_eq_of_lt hk]
      · have : p.val ≠ k := fun h' => h (Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt hk, h']))
        rw [if_neg this, if_neg h]
    rw [this, dot_single_left]

lemma zb_parN (n m : ℕ) : zb (parN n m) = ((List.range n).map fun i => zb (m.testBit i)).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parN_succ, zb_xor, ih, List.range_succ]; simp

lemma sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (f : α → ZMod 2) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

lemma dot_synRow (h q : ℕ) (hq : 7 * q + 7 ≤ N) (x : Pat N) :
    dot (rowP (synRow h q)) x = zb (parN 7 (h &&& blockbits x q)) := by
  rw [dot_rowP _ ?_ ?_, zb_parN]
  · unfold synRow
    rw [List.map_map, sum_filter_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [Function.comp, Nat.testBit_and, testBit_blockbits x q i hi]
    generalize x (Fin.ofNat N (7 * q + i)) = v
    cases h.testBit i <;> rcases z2_cases v with rfl | rfl <;> rfl
  · unfold synRow
    exact ((List.nodup_range).filter _).map (fun a b h => by simpa using h)
  · intro k hk
    simp only [synRow, List.mem_map, List.mem_filter, List.mem_range] at hk
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hk; omega

lemma dot_dataMap (q : ℕ) (hq : 7 * q + 7 ≤ N) (x : Pat N) :
    dot (rowP (dataMap q)) x = zb (lg (blockbits x q)) := by
  have : dataMap q = synRow 127 q := by
    unfold dataMap synRow
    congr 1
  rw [this, dot_synRow 127 q hq, lg]
  congr 2
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 7
  · have h127 : Nat.testBit 127 i = true := by interval_cases i <;> rfl
    rw [h127, Bool.true_and]
  · have : (blockbits x q).testBit i = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (blockbits_lt x q) (by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; simp

/-! ## The decoded value of a level-1 row -/

theorem syn_bits : ∀ e ∈ masks, syn e =
    Nat.bit (parN 7 (15 &&& e)) (Nat.bit (parN 7 (54 &&& e)) (Nat.bit (parN 7 (108 &&& e)) 0)) := by
  decide +kernel

lemma blockSyn_true (U V : Pat N) (q : ℕ) (hq : 7 * q + 7 ≤ N) :
    blockSyn (fun w => dot (rowP w) U) V q = syn (blockbits (U + V) q) := by
  have hb := blockbits_lt (U + V) q
  rw [syn_bits _ (List.mem_range.mpr hb)]
  unfold blockSyn
  simp only [hrows, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have e : ∀ h, dot (rowP (((List.range 7).filter fun i => h.testBit i).map (7 * q + ·))) U +
      dot (rowP (((List.range 7).filter fun i => h.testBit i).map (7 * q + ·))) V =
      zb (parN 7 (h &&& blockbits (U + V) q)) := by
    intro h
    rw [← dot_add_right]
    exact dot_synRow h q hq (U + V)
  rw [e, e, e]
  have hz : ∀ b : Bool, decide (zb b = 1) = b := by intro b; cases b <;> rfl
  rw [hz, hz, hz]

lemma dot_encRow (n1 : ℕ) (hn : 7 * n1 ≤ N) (w1 : ℕ) (x : Pat N) :
    dot (rowP (encRow n1 w1)) x =
      (((List.range n1).filter fun q => w1.testBit q).map fun q => dot (rowP (dataMap q)) x).sum := by
  have hnd : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q < n1) → (l.flatMap dataMap).Nodup := by
    intro l hl hlt
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih (List.nodup_cons.mp hl).2 (fun q' h => hlt q' (by simp [h])),
        ?_⟩
      · unfold dataMap; exact (List.nodup_range).map (fun a b h => by omega)
      · intro a ha b hb hab
        subst hab
        simp only [dataMap, List.mem_map, List.mem_range] at ha
        simp only [List.mem_flatMap, dataMap, List.mem_map, List.mem_range] at hb
        obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨q', hq', i', hi', he⟩ := hb
        have : q' ≠ q := fun h => (List.nodup_cons.mp hl).1 (h ▸ hq')
        omega
  unfold encRow
  have hlt : ∀ k ∈ ((List.range n1).filter fun q => w1.testBit q).flatMap dataMap, k < N := by
    intro k hk
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range, dataMap, List.mem_map] at hk
    obtain ⟨q, ⟨hq, _⟩, i, hi, rfl⟩ := hk; omega
  rw [dot_rowP _ (hnd _ ((List.nodup_range).filter _) (fun q h => by
    simp only [List.mem_filter, List.mem_range] at h; exact h.1)) hlt]
  have hsum : ∀ l : List ℕ, (∀ q ∈ l, q < n1) →
      ((l.flatMap dataMap).map fun k => x (Fin.ofNat N k)).sum =
        (l.map fun q => dot (rowP (dataMap q)) x).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ih (fun q' h => hl q' (by simp [h]))]
      congr 1
      have hq := hl q (by simp)
      rw [dot_rowP _ ?_ ?_]
      · unfold dataMap; exact (List.nodup_range).map (fun a b h => by omega)
      · intro k hk; simp only [dataMap, List.mem_map, List.mem_range] at hk
        obtain ⟨i, hi, rfl⟩ := hk; omega
  exact hsum _ (fun q h => by simp only [List.mem_filter, List.mem_range] at h; exact h.1)

lemma zb_Dec (e : ℕ) (he : e < 128) : zb (Dec e) = zb (lg e) + zb (lg (dec (syn e))) := by
  unfold Dec
  have h1 : syn e < 8 := syn_lt e (List.mem_range.mpr he)
  rw [lg_xor e (List.mem_range.mpr he) _ (List.mem_range.mpr (dec_lt _ (List.mem_range.mpr h1))),
    zb_xor]

/-- **The decoded value of a level-1 row.** With the true oracle of `U`, it is the sum over the
row's blocks of the decoded logical value of `U + V`. -/
theorem val1_eq (n1 : ℕ) (hn : 7 * n1 ≤ N) (U V : Pat N) (w1 : ℕ) :
    val1 n1 (fun w => dot (rowP w) U) V w1 =
      (((List.range n1).filter fun q => w1.testBit q).map fun q => recBit (U + V) q).sum := by
  unfold val1
  beta_reduce
  rw [dot_encRow n1 hn w1 U, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  simp only [List.mem_filter, List.mem_range] at hq
  have hq7 : 7 * q + 7 ≤ N := by omega
  rw [blockSyn_true U V q hq7, recBit, zb_Dec _ (blockbits_lt _ _), ← dot_dataMap q hq7,
    dot_add_right]
  abel

end L2

end Q

end FTQC
