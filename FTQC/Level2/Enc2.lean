/-
# Level 2: placed certificate pieces, and one macro step on sums of them

* `placed_enc`: the placed encoded block pattern of a location is `encP` on its image.
* `placed_gen`: a placed input-block generator is the global `stabG`.
* `placed_row`: a placed template row is the global row.
* `enc_decomp`: `encP X` is the sum over the locations of a macro step of their placed encoded
  block patterns, plus the rest (outside every image).
* `macro_step`: propagating a sum of placed mask patterns plus a pattern outside every image
  through a macro step propagates each placed pattern through its template.
-/
import FTQC.Level2.Enc

namespace FTQC

namespace Q

namespace L2

open Finset Classical

variable {n1 : ℕ} {N : ℕ} [NeZero N]

lemma gat_lt (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G) (i : ℕ)
    (hi : i < (ltypeOf p.1).m) : (gat (mapOf p) i : Fin N).val = (mapOf p).getD i 0 := by
  have hl : i < (mapOf p).length := by rw [mapOf, locMap_length]; exact hi
  rw [gat_val' (mapOf p) i hl (hG.2 p hp _ (List.getElem_mem hl)), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]

/-- entries of the maps of two locations at different positions differ -/
lemma map_disj (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (A B : List (Op n1 × ℕ))
    (p : Op n1 × ℕ) (hAB : G = A ++ p :: B) (y : Op n1 × ℕ) (hy : y ∈ A ++ B) (a b : ℕ)
    (ha : a ∈ mapOf y) (hb : b ∈ mapOf p) : a ≠ b := by
  have hnd := hG.1
  rw [hAB, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd
  have hm1 : a ∈ (A ++ B).flatMap mapOf := List.mem_flatMap.mpr ⟨y, hy, ha⟩
  rw [List.flatMap_append, List.mem_append] at hm1
  rcases hm1 with h | h
  · exact hnd.2.2 _ h _ (List.mem_append_left _ hb)
  · exact fun e => hnd.2.1.2.2 _ hb _ h e.symm

/-- the images of two locations at different positions are disjoint -/
lemma img_disj (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (A B : List (Op n1 × ℕ))
    (p : Op n1 × ℕ) (hAB : G = A ++ p :: B) (y : Op n1 × ℕ) (hy : y ∈ A ++ B) (Q : Fin N)
    (hQ : Q ∈ imgOf p) : Q ∉ imgOf y := by
  intro hQy
  have hyG : y ∈ G := by rw [hAB]; rcases List.mem_append.mp hy with h | h <;> simp [h]
  have hpG : p ∈ G := by rw [hAB]; simp
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨⟨i, hi⟩, _, hi'⟩ := Finset.mem_image.mp hQy
  have e := congrArg Fin.val hi'
  rw [gat_lt G hG y hyG i hi, gat_lt G hG p hpG k hk] at e
  have hly : i < (mapOf y).length := by rw [mapOf, locMap_length]; exact hi
  have hlp : k < (mapOf p).length := by rw [mapOf, locMap_length]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hly, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlp, Option.getD_some, Option.getD_some] at e
  exact map_disj G hG A B p hAB y hy _ _ (List.getElem_mem hly) (List.getElem_mem hlp) e

/-! ## Sums over a macro step -/

lemma list_sum_apply (l : List (Pat N × Pat N)) (Q : Fin N) :
    l.sum.1 Q = (l.map fun x => x.1 Q).sum ∧ l.sum.2 Q = (l.map fun x => x.2 Q).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => simp [List.sum_cons, ih.1, ih.2]

lemma sum_at (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (F : Op n1 × ℕ → Pat N × Pat N)
    (hF : ∀ p ∈ G, SuppIn (imgOf p) (F p)) (p : Op n1 × ℕ) (hp : p ∈ G) (Q : Fin N)
    (hQ : Q ∈ imgOf p) : ((G.map F).sum).1 Q = (F p).1 Q ∧ ((G.map F).sum).2 Q = (F p).2 Q := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  have hz : ∀ y ∈ A ++ B, (F y).1 Q = 0 ∧ (F y).2 Q = 0 := by
    intro y hy
    have hyG : y ∈ G := by rw [hAB]; rcases List.mem_append.mp hy with h | h <;> simp [h]
    have hout := img_disj G hG A B p hAB y hy Q hQ
    obtain ⟨h1, h2⟩ := hF y hyG
    simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
    exact ⟨h1 Q hout, h2 Q hout⟩
  have hsum : ∀ (l : List (Op n1 × ℕ)), (∀ y ∈ l, (F y).1 Q = 0 ∧ (F y).2 Q = 0) →
      ((l.map F).sum).1 Q = 0 ∧ ((l.map F).sum).2 Q = 0 := by
    intro l hl
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons y l ih =>
      obtain ⟨i1, i2⟩ := ih fun z hz => hl z (by simp [hz])
      obtain ⟨h1, h2⟩ := hl y (by simp)
      simp [List.sum_cons, i1, i2, h1, h2]
  obtain ⟨a1, a2⟩ := hsum A fun y hy => hz y (List.mem_append_left _ hy)
  obtain ⟨b1, b2⟩ := hsum B fun y hy => hz y (List.mem_append_right _ hy)
  rw [hAB, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  simp [a1, a2, b1, b2]

lemma sum_out (G : List (Op n1 × ℕ)) (F : Op n1 × ℕ → Pat N × Pat N)
    (hF : ∀ p ∈ G, SuppIn (imgOf p) (F p)) (Q : Fin N) (hQ : ∀ p ∈ G, Q ∉ imgOf p) :
    ((G.map F).sum).1 Q = 0 ∧ ((G.map F).sum).2 Q = 0 := by
  induction G with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨i1, i2⟩ := ih (fun z hz => hF z (by simp [hz])) fun z hz => hQ z (by simp [hz])
    obtain ⟨h1, h2⟩ := hF y (by simp)
    simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
    simp [List.sum_cons, i1, i2, h1 Q (hQ y (by simp)), h2 Q (hQ y (by simp))]

/-! ## Placed pieces -/

lemma qubits_val_lt (o : Op n1) (j : ℕ) (hj : j < o.qubits.length) :
    (o.qubits.map Fin.val).getD j 0 = (o.qubits[j]).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

/-- **The placed encoded block pattern.** -/
lemma placed_enc (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (X : Pat n1 × Pat n1) (i : Fin (ltypeOf p.1).m) :
    let v := placeP (N := N) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m
      (encN (ltypeOf p.1).blk (bitsOf p.1.qubits X.1), encN (ltypeOf p.1).blk (bitsOf p.1.qubits X.2)))
    (v : Pat N × Pat N).1 (gat (mapOf p) i.val) = (encP (N := N) n1 X).1 (gat (mapOf p) i.val) ∧
      (v : Pat N × Pat N).2 (gat (mapOf p) i.val) = (encP (N := N) n1 X).2 (gat (mapOf p) i.val) := by
  intro v
  obtain ⟨h1, h2⟩ := placeM_at (N := N) (mapOf p) (inj_of_DJ G hG p hp) _ i
  rw [h1, h2]
  simp only [encN_bit, encP]
  have hval := gat_lt G hG p hp i.val i.isLt
  by_cases hi : i.val < 7 * (ltypeOf p.1).nq
  · have hj : i.val / 7 < p.1.qubits.length := by rw [← nq_eq]; omega
    have hlay := layout_data p.2 p.1 i.val hi
    rw [qubits_val_lt _ _ hj] at hlay
    have hdiv : (gat (mapOf p) i.val : Fin N).val / 7 = (p.1.qubits[i.val / 7]).val := by
      rw [hval, mapOf, hlay]; omega
    have hlt : (gat (mapOf p) i.val : Fin N).val / 7 < n1 := by rw [hdiv]; exact Fin.isLt _
    have hfin : (⟨(gat (mapOf p) i.val : Fin N).val / 7, hlt⟩ : Fin n1) = p.1.qubits[i.val / 7] :=
      Fin.ext hdiv
    simp only [hi, decide_true, Bool.true_and, bitsOf_bit _ _ _ hj, dif_pos hlt, hfin]
    exact ⟨zb_decide _, zb_decide _⟩
  · have hrest := layout_rest p.2 p.1 i.val (by omega) i.isLt
    have hge : ¬ (gat (mapOf p) i.val : Fin N).val / 7 < n1 := by
      rw [hval, mapOf]; omega
    simp only [hi, decide_false, Bool.false_and, dif_neg hge]
    exact ⟨rfl, rfl⟩

lemma mem_imgOf (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (Q : Fin N) (i : ℕ) (hi : i < (ltypeOf p.1).m) (hQ : Q.val = (mapOf p).getD i 0) :
    Q ∈ imgOf p := by
  refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext ?_⟩
  rw [gat_lt G hG p hp i hi, hQ]

/-- a placed one-sector mask pattern is determined by its values on the image -/
lemma placeP_mask (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (x : ℕ) (s : Pat N)
    (hin : ∀ i : Fin (ltypeOf p.1).m, s (gat (mapOf p) i.val) = zb (x.testBit i.val))
    (hout : ∀ Q, Q ∉ imgOf p → s Q = 0) :
    placeP (N := N) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m (x, 0)) = (s, 0) ∧
      placeP (N := N) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m (0, x)) = (0, s) := by
  have hz : ∀ (Q : Fin N), (∑ i : Fin (ltypeOf p.1).m,
      if gat (mapOf p) i.val = Q then toPat (ltypeOf p.1).m 0 i else 0) = 0 := by
    intro Q; refine Finset.sum_eq_zero fun i _ => ?_; split_ifs <;> simp
  have hval : ∀ v : ℕ × ℕ, ∀ Q : Fin N, Q ∈ imgOf p → ∃ i : Fin (ltypeOf p.1).m,
      Q = gat (mapOf p) i.val := by
    intro v Q hQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨i, rfl⟩
  constructor
  · refine Prod.ext ?_ ?_ <;> funext Q
    · by_cases hQ : Q ∈ imgOf p
      · obtain ⟨i, rfl⟩ := hval (x, 0) Q hQ
        rw [(placeM_at (mapOf p) (inj_of_DJ G hG p hp) (x, 0) i).1]; exact (hin i).symm
      · rw [(placeP_out (mapOf p) _ Q hQ).1]; exact (hout Q hQ).symm
    · exact hz Q
  · refine Prod.ext ?_ ?_ <;> funext Q
    · exact hz Q
    · by_cases hQ : Q ∈ imgOf p
      · obtain ⟨i, rfl⟩ := hval (0, x) Q hQ
        rw [(placeM_at (mapOf p) (inj_of_DJ G hG p hp) (0, x) i).2]; exact (hin i).symm
      · rw [(placeP_out (mapOf p) _ Q hQ).2]; exact (hout Q hQ).symm

lemma zb_ite (c : Prop) [Decidable c] (b : Bool) :
    zb (if c then b else false) = if c then zb b else 0 := by split_ifs <;> rfl

/-- **The placed generator.** -/
lemma placed_gen (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (hnd : (p.1.qubits.map Fin.val).Nodup) (g : ℕ) (hg : g < 6 * p.1.qubits.length) :
    (placeP (N := N) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m (genN (ltypeOf p.1).blk g))) =
      stabG (p.1.qubits[g / 6]'(by omega)) (g % 6) := by
  obtain ⟨j, hjdef⟩ : ∃ j, j = g / 6 := ⟨_, rfl⟩
  have hj : j < p.1.qubits.length := by omega
  have hblk : (ltypeOf p.1).blk.getD j 0 = 7 * j := by
    rw [blk_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by
      rw [nq_eq]; exact hj)]; rfl
  have hmod : g % 6 % 3 = g % 3 := by omega
  have hmod6 : g % 6 % 6 = g % 6 := by omega
  have hq : p.1.qubits[g / 6]'(by omega) = p.1.qubits[j] := by simp [hjdef]
  rw [hq]
  set h := hrows.getD (g % 3) 0
  -- the value at an image point
  have hat : ∀ i : Fin (ltypeOf p.1).m,
      (h * 2 ^ (7 * j)).testBit i.val =
        (if ((gat (mapOf p) i.val : Fin N).val / 7 = (p.1.qubits[j]).val) then
          h.testBit ((gat (mapOf p) i.val : Fin N).val % 7) else false) := by
    intro i
    have hval := gat_lt G hG p hp i.val i.isLt
    rw [testBit_hrow_mul]
    by_cases hi : i.val < 7 * (ltypeOf p.1).nq
    · have hjj : i.val / 7 < p.1.qubits.length := by rw [← nq_eq]; omega
      have hlay := layout_data p.2 p.1 i.val hi
      rw [qubits_val_lt _ _ hjj] at hlay
      rw [hval, mapOf, hlay]
      have e1 : (7 * (p.1.qubits[i.val / 7]).val + i.val % 7) / 7 = (p.1.qubits[i.val / 7]).val := by
        omega
      have e2 : (7 * (p.1.qubits[i.val / 7]).val + i.val % 7) % 7 = i.val % 7 := by omega
      rw [e1, e2]
      by_cases hb : i.val / 7 = j
      · have h1 : 7 * j ≤ i.val ∧ i.val < 7 * j + 7 := by omega
        have h2 : i.val - 7 * j = i.val % 7 := by omega
        simp only [h1, and_self, decide_true, Bool.true_and, hb, if_true, h2]
        rfl
      · have hne : (p.1.qubits[i.val / 7]).val ≠ (p.1.qubits[j]).val := by
          intro he
          have h3 : (p.1.qubits.map Fin.val)[i.val / 7]'(by simp; exact hjj) =
              (p.1.qubits.map Fin.val)[j]'(by simp; exact hj) := by simp [he]
          exact hb ((List.Nodup.getElem_inj_iff hnd).mp h3)
        have h1 : ¬ (7 * j ≤ i.val ∧ i.val < 7 * j + 7) := by omega
        simp [h1, hne]
    · have hrest := layout_rest p.2 p.1 i.val (by omega) i.isLt
      rw [hval]
      have hne : (mapOf p).getD i.val 0 / 7 ≠ (p.1.qubits[j]).val := by
        have := (p.1.qubits[j]).isLt; rw [mapOf]; omega
      have h1 : ¬ (7 * j ≤ i.val ∧ i.val < 7 * j + 7) := by
        rw [nq_eq] at hi; omega
      rw [if_neg hne]; simp [h1]
  -- outside the image the generator vanishes
  have hout : ∀ Q : Fin N, Q ∉ imgOf p → Q.val / 7 ≠ (p.1.qubits[j]).val := by
    intro Q hQ hQj
    apply hQ
    have hi : 7 * j + Q.val % 7 < (ltypeOf p.1).m := by
      have := nq_le p.1; rw [nq_eq] at this; omega
    refine mem_imgOf G hG p hp Q (7 * j + Q.val % 7) hi ?_
    rw [mapOf, layout_data p.2 p.1 _ (by rw [nq_eq]; omega)]
    rw [show (7 * j + Q.val % 7) / 7 = j by omega, qubits_val_lt _ _ hj]
    omega
  let s : Pat N := fun Q => if Q.val / 7 = (p.1.qubits[j]).val then zb (h.testBit (Q.val % 7)) else 0
  have hs := placeP_mask G hG p hp (h * 2 ^ (7 * j)) s
    (fun i => by simp only [s]; rw [hat i, zb_ite])
    (fun Q hQ => by simp only [s]; rw [if_neg (hout Q hQ)])
  have hgen : genN (ltypeOf p.1).blk g = if g % 6 < 3 then (h * 2 ^ (7 * j), 0)
      else (0, h * 2 ^ (7 * j)) := by
    simp only [genN]; rw [← hjdef, hblk]
  simp only [stabG, hmod, hmod6]
  rw [hgen]
  split_ifs
  · exact hs.1
  · exact hs.2

lemma rowMask_bit (r : List ℕ) (i : ℕ) : (rowMask r).testBit i = decide (i ∈ r) := by
  induction r with
  | nil => simp [rowMask]
  | cons a r ih =>
    simp only [rowMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : a = i
    · subst h; simp
    · have h' : i ≠ a := Ne.symm h
      simp [h, h']

/-- **The placed row.** -/
lemma placed_row (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (r : List ℕ) (hr : ∀ i ∈ r, i < (ltypeOf p.1).m) :
    placeP (N := N) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m (0, rowMask r)) =
      (0, rowP (r.map fun i => (mapOf p).getD i 0)) := by
  have hinj := inj_of_DJ G hG p hp
  refine (placeP_mask G hG p hp (rowMask r) _ (fun i => ?_) (fun Q hQ => ?_)).2
  · simp only [rowP, rowMask_bit, List.mem_map]
    rw [gat_lt G hG p hp i.val i.isLt]
    by_cases hi : i.val ∈ r
    · rw [if_pos ⟨i.val, hi, rfl⟩]; simp [hi]; rfl
    · rw [if_neg]
      · simp [hi]; rfl
      · rintro ⟨i', hi', he⟩
        have := hinj ⟨i', hr i' hi'⟩ i (Fin.ext (by
          rw [gat_lt G hG p hp i' (hr i' hi'), gat_lt G hG p hp i.val i.isLt]; exact he))
        exact hi (by rw [← show i'= i.val from congrArg Fin.val this]; exact hi')
  · simp only [rowP, List.mem_map]
    rw [if_neg]
    rintro ⟨i', hi', he⟩
    exact hQ (mem_imgOf G hG p hp Q i' (hr i' hi') he.symm)

/-- the encoded pattern outside every image of a macro step -/
noncomputable def restG (G : List (Op n1 × ℕ)) (X : Pat n1 × Pat n1) : Pat N × Pat N :=
  (fun Q => if ∃ p ∈ G, Q ∈ imgOf p then 0 else (encP n1 X).1 Q,
   fun Q => if ∃ p ∈ G, Q ∈ imgOf p then 0 else (encP n1 X).2 Q)

/-- the placed encoded block pattern of a location -/
def encLoc (p : Op n1 × ℕ) (X : Pat n1 × Pat n1) : Pat N × Pat N :=
  placeP (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m
    (encN (ltypeOf p.1).blk (bitsOf p.1.qubits X.1), encN (ltypeOf p.1).blk (bitsOf p.1.qubits X.2)))

/-- **The encoded pattern, location by location.** -/
theorem enc_decomp (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (X : Pat n1 × Pat n1) :
    (encP n1 X : Pat N × Pat N) = (G.map fun p => encLoc p X).sum + restG G X := by
  have hF : ∀ p ∈ G, SuppIn (imgOf p) (encLoc (N := N) p X) := fun p _ => placeP_supp _ _
  refine Prod.ext ?_ ?_ <;> funext Q <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  all_goals
    by_cases h : ∃ p ∈ G, Q ∈ imgOf p
    · obtain ⟨p, hp, hQ⟩ := h
      obtain ⟨s1, s2⟩ := sum_at G hG _ hF p hp Q hQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨e1, e2⟩ := placed_enc G hG p hp X i
      simp only [restG]
      rw [if_pos ⟨p, hp, hQ⟩, add_zero]
      first | (rw [s1]; exact e1.symm) | (rw [s2]; exact e2.symm)
    · obtain ⟨s1, s2⟩ := sum_out G _ hF Q (fun p hp hQ => h ⟨p, hp, hQ⟩)
      simp only [restG, if_neg h, s1, s2, zero_add]

lemma restG_supp (G : List (Op n1 × ℕ)) (X : Pat n1 × Pat n1) (Q : Fin N)
    (hQ : ∃ p ∈ G, Q ∈ imgOf p) :
    (restG G X : Pat N × Pat N).1 Q = 0 ∧ (restG G X : Pat N × Pat N).2 Q = 0 := by
  simp only [restG]
  rw [if_pos hQ, if_pos hQ]
  exact ⟨rfl, rfl⟩

lemma propPat_list_sum {n : ℕ} (ops : List (Op n)) (l : List (Pat n × Pat n)) :
    propPat ops l.sum = (l.map (propPat ops)).sum := by
  induction l with
  | nil => exact propPat_zero' ops
  | cons x l ih => rw [List.sum_cons, propPat_add, ih, List.map_cons, List.sum_cons]

/-- **One macro step on a sum of placed patterns.** -/
theorem macro_step (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (x : Op n1 × ℕ → ℕ × ℕ)
    (R : Pat N × Pat N) (hR : ∀ Q, (∃ p ∈ G, Q ∈ imgOf p) → R.1 Q = 0 ∧ R.2 Q = 0) :
    propPat (Mf G) ((G.map fun p => placeP (N := N) (mapOf p) (ltypeOf p.1).m
        (mPP (ltypeOf p.1).m (x p))).sum + R) =
      (G.map fun p => placeP (N := N) (mapOf p) (ltypeOf p.1).m
        (mPP (ltypeOf p.1).m (mprop (ltypeOf p.1).tpl.flatten (x p)))).sum + R := by
  rw [propPat_add, propPat_list_sum, List.map_map]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨hio, hins⟩ := inside_Mf G hG p hp
    simp only [Function.comp]
    rw [place_prop (mapOf p) (inj_of_DJ G hG p hp) _ _ hio hins,
      mprop_sound _ _ (fun op hop => ((ok_ops p.1).2 op hop).1)]
  · let A : Finset (Fin N) := univ.filter fun Q => ¬ ∃ p ∈ G, Q ∈ imgOf p
    refine propPat_out _ A R ?_ ?_
    · constructor <;> simp only [supported, mem_filter, mem_univ, true_and, A, not_not] <;>
        intro Q hQ
      · exact (hR Q hQ).1
      · exact (hR Q hQ).2
    · intro op hop Q hQ hQA
      simp only [A, mem_filter, mem_univ, true_and] at hQA
      simp only [Mf, List.mem_flatten, List.mem_map, List.mem_range] at hop
      obtain ⟨_, ⟨j, _, rfl⟩, hop⟩ := hop
      obtain ⟨y, hy, hop⟩ := List.mem_flatMap.mp hop
      exact hQA ⟨y, hy, inside_own y j op hop Q hQ⟩

end L2

end Q

end FTQC
