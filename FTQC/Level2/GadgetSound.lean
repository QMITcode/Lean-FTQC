/-
# Level 2: soundness of the gadget checks, on bitmasks

* `mprop_xor`: frame propagation of bitmasks is linear.
* `mK_shift`: a start pattern that is silent on every key shifts the local corrected frame by its
  plain propagation.
* `mdec_code`: decoding is additive on codewords.
-/
import FTQC.Level2.GadgetCheck2

namespace FTQC

namespace Q

namespace L2

/-- xor of mask pairs -/
def pxor (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ^^^ b.1, a.2 ^^^ b.2)

lemma setB_xor (a b q : ℕ) (v w : Bool) : setB (a ^^^ b) q (xor v w) = setB a q v ^^^ setB b q w := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold setB
  by_cases hi : i = q
  · subst hi
    split_ifs <;> simp_all [Nat.testBit_xor, Nat.testBit_two_pow] <;>
      cases v <;> cases w <;> simp_all
  · have hne : q ≠ i := Ne.symm hi
    split_ifs <;> simp [Nat.testBit_xor, Nat.testBit_two_pow, hne]

lemma mstep_xor (op : OpN) (a b : ℕ × ℕ) : mstep (pxor a b) op = pxor (mstep a op) (mstep b op) := by
  cases op with
  | cx c t =>
    simp only [mstep, pxor, Nat.testBit_xor]
    refine Prod.ext ?_ ?_
    · cases ha : a.1.testBit c <;> cases hb : b.1.testBit c <;> simp [Nat.xor_comm, Nat.xor_assoc,
        Nat.xor_left_comm]
    · cases ha : a.2.testBit t <;> cases hb : b.2.testBit t <;> simp [Nat.xor_comm, Nat.xor_assoc,
        Nat.xor_left_comm]
  | pX q =>
    simp only [mstep, pxor, Nat.testBit_xor]
    exact Prod.ext (setB_xor _ _ _ _ _) (setB_xor _ _ _ _ _)
  | mX q =>
    simp only [mstep, pxor, Nat.testBit_xor]
    exact Prod.ext (setB_xor _ _ _ _ _) (setB_xor _ _ _ _ _)
  | pZ q => rfl
  | mZ q => rfl

lemma mprop_xor (ops : List OpN) (a b : ℕ × ℕ) :
    mprop ops (pxor a b) = pxor (mprop ops a) (mprop ops b) := by
  induction ops generalizing a b with
  | nil => rfl
  | cons op ops ih => simp only [mprop, List.foldl_cons] at ih ⊢; rw [mstep_xor, ih]

lemma parN_xor (n a b : ℕ) : parN n (a ^^^ b) = xor (parN n a) (parN n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parN_succ, parN_succ, parN_succ, ih, Nat.testBit_xor]
    cases parN n a <;> cases parN n b <;> cases a.testBit n <;> cases b.testBit n <;> rfl

lemma mkey_xor (L : LType) (keys : List ℕ) (x y : ℕ)
    (hy : ∀ i ∈ keys, parN L.m (rowMask (L.rows.getD i []) &&& y) = false) :
    mkey L keys (x ^^^ y) = mkey L keys x := by
  unfold mkey
  induction keys with
  | nil => rfl
  | cons i l ih =>
    have hd : rowMask (L.rows.getD i []) &&& (x ^^^ y) =
        (rowMask (L.rows.getD i []) &&& x) ^^^ (rowMask (L.rows.getD i []) &&& y) := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases (rowMask (L.rows.getD i [])).testBit b <;> simp
    rw [List.foldr_cons, List.foldr_cons, ih fun j hj => hy j (by simp [hj]), hd,
      parN_xor, hy i (by simp), Bool.xor_false]

lemma mcorr_xor (L : LType) (t x y : ℕ)
    (hy : ∀ s ∈ L.steps, s.tick = t → ∀ i ∈ s.keys, parN L.m (rowMask (L.rows.getD i []) &&& y) = false) :
    mcorr L t (x ^^^ y) = mcorr L t x := by
  unfold mcorr
  have : ∀ s ∈ L.steps.filter (fun s => s.tick == t), mkey L s.keys (x ^^^ y) = mkey L s.keys x := by
    intro s hs
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
    exact mkey_xor L s.keys x y (hy s h1 (by simpa using h2))
  generalize L.steps.filter (fun s => s.tick == t) = l at this
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldr_cons, List.foldr_cons, this s (by simp), ih fun s' h => this s' (by simp [h])]

lemma plainM_succ (L : LType) (t : ℕ) (w : ℕ × ℕ) (ht : t < L.tpl.length) :
    plainM L (t + 1) w = mprop (L.tpl.getD t []) (plainM L t w) := by
  unfold plainM
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatten_append,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  simp [mprop, List.foldl_append]

/-- **Silent patterns shift the local corrected frame.** -/
theorem mK_shift (L : LType) (hL : L.tpl.length = 16) (ins : ℕ → ℕ × ℕ) (u w : ℕ × ℕ)
    (hw : ∀ s ∈ L.steps, s.tick < 16 → ∀ i ∈ s.keys,
      parN L.m (rowMask (L.rows.getD i []) &&& (plainM L (s.tick + 1) w).1) = false) :
    ∀ t ≤ 16, mK L ins (pxor u w) t = pxor (mK L ins u t) (plainM L t w) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mK_succ, mK_succ, ih (by omega), plainM_succ L t w (by omega)]
    unfold mtick
    simp only
    rw [mprop_xor]
    simp only [pxor]
    have e1 : (mprop (L.tpl.getD t []) (mK L ins u t)).1 ^^^ (mprop (L.tpl.getD t []) (plainM L t w)).1 ^^^
        (ins t).1 = ((mprop (L.tpl.getD t []) (mK L ins u t)).1 ^^^ (ins t).1) ^^^
          (mprop (L.tpl.getD t []) (plainM L t w)).1 := by
      rw [Nat.xor_assoc, Nat.xor_comm (mprop _ (plainM L t w)).1, ← Nat.xor_assoc]
    rw [e1, mcorr_xor L t _ _ (fun s hs hst i hi => by
      have := hw s hs (by omega) i hi
      rw [hst, plainM_succ L t w (by omega)] at this
      exact this)]
    refine Prod.ext ?_ ?_ <;>
    · apply Nat.eq_of_testBit_eq; intro b
      simp only [Nat.testBit_xor]
      generalize (mprop (L.tpl.getD t []) (mK L ins u t)).1.testBit b = a1
      generalize (mprop (L.tpl.getD t []) (mK L ins u t)).2.testBit b = a2
      generalize (mprop (L.tpl.getD t []) (plainM L t w)).1.testBit b = a3
      generalize (mprop (L.tpl.getD t []) (plainM L t w)).2.testBit b = a4
      generalize (ins t).1.testBit b = a5
      generalize (ins t).2.testBit b = a6
      generalize (mcorr L t ((mprop (L.tpl.getD t []) (mK L ins u t)).1 ^^^ (ins t).1)).1.testBit b = a7
      generalize (mcorr L t ((mprop (L.tpl.getD t []) (mK L ins u t)).1 ^^^ (ins t).1)).2.testBit b = a8
      revert a1 a2 a3 a4 a5 a6 a7 a8
      decide

/-! ## Decoding is additive on codewords -/

lemma blk_xor (a b o : ℕ) : (a ^^^ b) / 2 ^ o % 128 = (a / 2 ^ o % 128) ^^^ (b / 2 ^ o % 128) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : ℕ) = 2 ^ 7 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  cases decide (i < 7) <;> simp

lemma blk_lt (a o : ℕ) : a / 2 ^ o % 128 ∈ masks := by
  simp only [masks, List.mem_range]; exact Nat.mod_lt _ (by norm_num)

lemma Dec_add_code (v c : ℕ) (hv : v ∈ masks) (hc : c ∈ masks) (hcs : syn c = 0) :
    Dec (v ^^^ c) = xor (Dec v) (Dec c) := by
  have h1 := Dec_codeword c hc hcs v hv
  have h2 := Dec_codeword c hc hcs 0 (by simp [masks])
  rw [Nat.xor_zero] at h2
  rw [Nat.xor_comm, h1, h2, show Dec 0 = false from rfl, Bool.xor_false, Bool.xor_comm]

lemma foldr_bit_xor (l1 l2 : List Bool) (h : l1.length = l2.length) :
    (List.zipWith xor l1 l2).foldr Nat.bit 0 = l1.foldr Nat.bit 0 ^^^ l2.foldr Nat.bit 0 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.zipWith_cons_cons, List.foldr_cons]
      rw [ih l2 (by simpa using h)]
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero => simp [Nat.testBit_bit_zero, Nat.testBit_xor]
      | succ i => simp [Nat.testBit_bit_succ, Nat.testBit_xor]

/-- the blocks of a pair of masks at the given offsets are codewords -/
def CodeOn (blk : List ℕ) (c : ℕ × ℕ) : Prop :=
  ∀ o ∈ blk, syn (c.1 / 2 ^ o % 128) = 0 ∧ syn (c.2 / 2 ^ o % 128) = 0

lemma mdec_code (blk : List ℕ) (v c : ℕ × ℕ) (hc : CodeOn blk c) :
    mdec blk (pxor v c) = pxor (mdec blk v) (mdec blk c) := by
  simp only [mdec, pxor]
  refine Prod.ext ?_ ?_ <;> simp only
  · rw [← foldr_bit_xor _ _ (by simp)]
    congr 1
    rw [List.zipWith_map]
    simp only [List.zipWith_self]
    refine List.map_congr_left fun o ho => ?_
    rw [blk_xor, Dec_add_code _ _ (blk_lt _ _) (blk_lt _ _) (hc o ho).1]
  · rw [← foldr_bit_xor _ _ (by simp)]
    congr 1
    rw [List.zipWith_map]
    simp only [List.zipWith_self]
    refine List.map_congr_left fun o ho => ?_
    rw [blk_xor, Dec_add_code _ _ (blk_lt _ _) (blk_lt _ _) (hc o ho).2]

lemma syn_code_xor (a b : ℕ) (ha : syn a = 0) (hb : syn b = 0) (ha' : a ∈ masks) (hb' : b ∈ masks) :
    syn (a ^^^ b) = 0 := by rw [syn_xor a ha' b hb', ha, hb]; rfl

lemma codeOn_xor (blk : List ℕ) (a b : ℕ × ℕ) (ha : CodeOn blk a) (hb : CodeOn blk b) :
    CodeOn blk (pxor a b) := by
  intro o ho
  simp only [pxor]
  rw [blk_xor, blk_xor]
  exact ⟨syn_code_xor _ _ (ha o ho).1 (hb o ho).1 (blk_lt _ _) (blk_lt _ _),
    syn_code_xor _ _ (ha o ho).2 (hb o ho).2 (blk_lt _ _) (blk_lt _ _)⟩

/-! ## Codeword inputs drop out -/

/-- the properties of an input codeword pattern -/
def GoodC (L : LType) (c : ℕ × ℕ) : Prop :=
  (∀ s ∈ L.steps, ∀ i ∈ s.keys,
    parN L.m (rowMask (L.rows.getD i []) &&& (plainM L (s.tick + 1) c).1) = false) ∧
  CodeOn L.blk (plainM L 16 c) ∧ CodeOn L.blk c ∧
  mdec L.blk (plainM L 16 c) = mprop L.l1 (mdec L.blk c)

lemma mstep_zero (op : OpN) : mstep (0, 0) op = (0, 0) := by
  cases op <;> simp [mstep, setB]

lemma mprop_zero (ops : List OpN) : mprop ops (0, 0) = (0, 0) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [mprop, List.foldl_cons] at ih ⊢; rw [mstep_zero, ih]

lemma parN_zero (n : ℕ) : parN n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parN_succ, ih]; simp

lemma mdec_zero (blk : List ℕ) : mdec blk (0, 0) = (0, 0) := by
  simp only [mdec, Nat.zero_div, Nat.zero_mod]
  have : ∀ l : List ℕ, (l.map fun _ => Dec 0).foldr Nat.bit 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl
  rw [this]

lemma syn_zero : syn 0 = 0 := by decide

lemma goodC_zero (L : LType) : GoodC L (0, 0) := by
  have hp : ∀ t, plainM L t (0, 0) = (0, 0) := fun t => mprop_zero _
  refine ⟨fun s _ i _ => by rw [hp, Nat.and_zero, parN_zero],
    fun o _ => by rw [hp]; simp [syn_zero], fun o _ => by simp [syn_zero],
    by rw [hp, mdec_zero, mprop_zero]⟩

lemma goodC_xor (L : LType) (a b : ℕ × ℕ) (ha : GoodC L a) (hb : GoodC L b) : GoodC L (pxor a b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨fun s hs i hi => ?_, ?_, codeOn_xor _ _ _ a3 b3, ?_⟩
  · rw [show plainM L (s.tick + 1) (pxor a b) = pxor (plainM L (s.tick + 1) a) (plainM L (s.tick + 1) b)
      from mprop_xor _ _ _]
    simp only [pxor]
    have hd : rowMask (L.rows.getD i []) &&& ((plainM L (s.tick + 1) a).1 ^^^ (plainM L (s.tick + 1) b).1)
        = (rowMask (L.rows.getD i []) &&& (plainM L (s.tick + 1) a).1) ^^^
          (rowMask (L.rows.getD i []) &&& (plainM L (s.tick + 1) b).1) := by
      apply Nat.eq_of_testBit_eq; intro b'
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases (rowMask (L.rows.getD i [])).testBit b' <;> simp
    rw [hd, parN_xor, a1 s hs i hi, b1 s hs i hi]; rfl
  · rw [show plainM L 16 (pxor a b) = pxor (plainM L 16 a) (plainM L 16 b) from mprop_xor _ _ _]
    exact codeOn_xor _ _ _ a2 b2
  · rw [show plainM L 16 (pxor a b) = pxor (plainM L 16 a) (plainM L 16 b) from mprop_xor _ _ _,
      mdec_code _ _ _ b2, mdec_code _ _ _ b3, a4, b4, mprop_xor]

lemma goodC_of_check (L : LType) (hs : silentOK L = true) (hc : inCodesOK L = true) (w : ℕ × ℕ)
    (hw : w ∈ inCodes L) : GoodC L w := by
  have h1 := List.all_eq_true.mp hs w hw
  have h2 := List.all_eq_true.mp hc w hw
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
    isCode] at h1 h2
  obtain ⟨k1, k2, k3⟩ := h1
  exact ⟨fun s hs i hi => k1 s hs i hi, fun o ho => k2 o ho, fun o ho => h2 o ho, k3⟩

/-- a xor of input codewords -/
def CodeIn (L : LType) (c : ℕ × ℕ) : Prop :=
  ∃ l : List (ℕ × ℕ), (∀ w ∈ l, w ∈ inCodes L) ∧ c = l.foldr pxor (0, 0)

lemma goodC_of_codeIn (L : LType) (hs : silentOK L = true) (hc : inCodesOK L = true) (c : ℕ × ℕ)
    (h : CodeIn L c) : GoodC L c := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => exact goodC_zero L
  | cons w l ih =>
    rw [List.foldr_cons]
    exact goodC_xor L _ _ (goodC_of_check L hs hc w (hl w (by simp)))
      (ih fun w' h => hl w' (by simp [h]))

lemma pxor_comm (a b : ℕ × ℕ) : pxor a b = pxor b a := by
  simp only [pxor, Nat.xor_comm]

/-- **Codeword inputs drop out of the decoded insertion.** -/
theorem mdelta_code (L : LType) (hL : L.tpl.length = 16) (hs : silentOK L = true)
    (hcs : inCodesOK L = true) (c : ℕ × ℕ) (hc : CodeIn L c) (e : ℕ × ℕ) (ins : ℕ → ℕ × ℕ) :
    mdelta L (pxor c e) ins = mdelta L e ins := by
  have hg := goodC_of_codeIn L hs hcs c hc
  obtain ⟨g1, g2, g3, g4⟩ := hg
  unfold mdelta
  simp only
  rw [pxor_comm c e, mK_shift L hL ins e c (fun s hs _ i hi => g1 s hs i hi) 16 le_rfl,
    mdec_code _ _ _ g2]
  by_cases hinb : L.inb = []
  · -- no input blocks: the codeword is zero
    obtain ⟨l, hl, rfl⟩ := hc
    have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons w l => exact absurd (hl w (by simp)) (by simp [inCodes, hinb])
    subst hl0
    simp only [List.foldr_nil, if_pos hinb]
    rw [show plainM L 16 (0, 0) = (0, 0) from mprop_zero _, mdec_zero]
    simp [pxor]
  · rw [if_neg hinb, if_neg hinb, mdec_code _ _ _ g3, mprop_xor, g4]
    simp only [pxor]
    refine Prod.ext ?_ ?_ <;> simp only <;>
    · apply Nat.eq_of_testBit_eq; intro b
      simp only [Nat.testBit_xor]
      generalize (mdec L.blk (mK L ins e 16)).1.testBit b = a1
      generalize (mdec L.blk (mK L ins e 16)).2.testBit b = a2
      generalize (mprop L.l1 (mdec L.blk c)).1.testBit b = a3
      generalize (mprop L.l1 (mdec L.blk c)).2.testBit b = a4
      generalize (mprop L.l1 (mdec L.blk e)).1.testBit b = a5
      generalize (mprop L.l1 (mdec L.blk e)).2.testBit b = a6
      revert a1 a2 a3 a4 a5 a6
      decide

/-! ## The gadget lemmas -/

lemma mkey_zero (L : LType) (keys : List ℕ) : mkey L keys 0 = 0 := by
  unfold mkey
  induction keys with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Nat.and_zero, parN_zero]; rfl

lemma mcorr_zero (L : LType) (hz : zeroOK L = true) (t : ℕ) : mcorr L t 0 = (0, 0) := by
  unfold mcorr
  have h0 : ∀ s ∈ L.steps.filter (fun s => s.tick == t), lookupT 0 s.table % 128 = 0 := by
    intro s hs
    exact beq_iff_eq.mp (List.all_eq_true.mp hz s (List.mem_filter.mp hs).1)
  generalize L.steps.filter (fun s => s.tick == t) = l at h0
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldr_cons, ih fun s' h => h0 s' (by simp [h]), mkey_zero, h0 s (by simp)]
    split_ifs <;> simp

/-- with zero input and no insertion before tick `t`, the frame is zero up to tick `t` -/
lemma mK_zero_before (L : LType) (hz : zeroOK L = true) (ins : ℕ → ℕ × ℕ) (t : ℕ)
    (h : ∀ j < t, ins j = (0, 0)) : mK L ins (0, 0) t = (0, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mK_succ, ih fun j hj => h j (by omega)]
    unfold mtick
    simp only [mprop_zero, h t (by omega), Nat.xor_zero, mcorr_zero L hz]

/-- **A single fault with codeword input.** -/
theorem gadget_single (L : LType) (hL : L.tpl.length = 16) (hs : silentOK L = true)
    (hcs : inCodesOK L = true) (hz : zeroOK L = true) (t : ℕ) (ht : t ≤ 16)
    (h1 : singleOK_t L t = true) (c : ℕ × ℕ) (hc : CodeIn L c) (tq : ℕ × List ℕ)
    (htq : tq ∈ liveLocs L) (hqt : tq.1 = t) (p : ℕ × ℕ) (hp : p ∈ paulisOn tq.2) :
    mainM L (mdelta L c fun j => if j = t then p else (0, 0)) = (0, 0) := by
  rw [show c = pxor c (0, 0) by simp [pxor], mdelta_code L hL hs hcs c hc]
  have hchk := List.all_eq_true.mp h1 tq (List.mem_filter.mpr ⟨htq, by simp [hqt]⟩)
  have hchk2 := beq_iff_eq.mp (List.all_eq_true.mp hchk p hp)
  unfold mdelta
  simp only
  rw [show (16 : ℕ) = t + (16 - t) by omega, mK_split, mK_zero_before L hz _ t (fun j hj => by
    rw [if_neg (by omega)])]
  have hpa : (if L.inb = [] then ((0 : ℕ), (0 : ℕ)) else mdec L.blk (0, 0)) = (0, 0) := by
    split_ifs <;> simp [mdec_zero]
  rw [hpa, mprop_zero]
  simp only [Nat.xor_zero]
  exact hchk2

/-- **A residual on one input block, with codeword input and no fault.** -/
theorem gadget_resid (L : LType) (hL : L.tpl.length = 16) (hs : silentOK L = true)
    (hcs : inCodesOK L = true) (o : ℕ) (h1 : residOK_o L o = true) (c : ℕ × ℕ) (hc : CodeIn L c)
    (a b : ℕ) (ha : a < 8) (hb : b < 8) :
    mdelta L (pxor c (if a = 0 then 0 else 2 ^ (o + a - 1), if b = 0 then 0 else 2 ^ (o + b - 1)))
      (fun _ => (0, 0)) = (0, 0) := by
  rw [mdelta_code L hL hs hcs c hc]
  have := List.all_eq_true.mp (List.all_eq_true.mp h1 a (List.mem_range.mpr ha)) b
    (List.mem_range.mpr hb)
  exact beq_iff_eq.mp this

end L2

end Q

end FTQC
