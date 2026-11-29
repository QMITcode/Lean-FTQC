/-
# Level 2: the level-1 side of one macro step

For a level-1 circuit `C1` and its tick `k` with the locations `seg C1 k` (operations and idles):

* `Reach1 C1 k P`: `P` is the propagation of a Z-type start through the first `k` ticks.
* `seg_local`: a tick acts on each location's qubits as that location's operation.
* `loc_bits`: in bitmasks on the location's qubits, the level-1 operation `l1` of its type.
* `seg_avoid`: qubits of no location keep their values.
* `prep_kind`: at a preparation, the new pattern has no X part (`prepZ`) or no Z part (`prepX`).
* `live_in`, `live_next`: the inputs of a non-preparation location are live; a qubit live after
  the tick is on a non-measurement location of it.
-/
import FTQC.Level2.Enc2

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1)

/-- the operations of the first `k` ticks -/
def ops1B (k : ℕ) : List (Op n1) := (C1.ticks.take k).flatten

/-- the level-1 patterns reachable after `k` ticks from a Z-type start -/
def Reach1 (k : ℕ) (P : Pat n1 × Pat n1) : Prop := ∃ z : Pat n1, propPat (ops1B C1 k) (0, z) = P

/-- live after `k` ticks: prepared and not measured -/
def live1 (k : ℕ) (q : Fin n1) : Prop := q ∈ C1.preppedBefore k ∧ q ∉ C1.measuredBefore k

lemma ops1B_succ (k : ℕ) (hk : k < C1.ticks.length) :
    ops1B C1 (k + 1) = ops1B C1 k ++ C1.ticks[k] := by
  rw [ops1B, ops1B, List.take_add_one, List.getElem?_eq_getElem hk, List.flatten_append]
  simp

lemma macroList_get (k : ℕ) (hk : k < C1.ticks.length) :
    (macroList C1)[k]'(by simp [macroList, hk]) = seg C1 k := by
  simp [macroList, seg, tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma propPat_seg (k : ℕ) (v : Pat n1 × Pat n1) : propPat (seg C1 k) v = propPat (tickOps C1 k) v := by
  unfold seg
  rw [propPat, List.foldl_append, ← propPat, ← propPat, propPat_idles]

/-- **A tick on a location's qubits.** -/
lemma seg_local (hV : C1.Valid) (k : ℕ) (hk : k < C1.ticks.length) (o : Op n1) (ho : o ∈ seg C1 k)
    (v : Pat n1 × Pat n1) (q : Fin n1) (hq : q ∈ o.qubits) :
    (propPat (seg C1 k) v).1 q = (o.fwd v).1 q ∧ (propPat (seg C1 k) v).2 q = (o.fwd v).2 q := by
  have hnd := seg_nodup C1 hV k hk
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ho
  set Q := o.qubits.toFinset
  have hout : ∀ op ∈ A ++ B, op.Outside Q := by
    intro op hop r hr hrQ
    rw [hAB, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd
    have hro : r ∈ o.qubits := List.mem_toFinset.mp hrQ
    rcases List.mem_append.mp hop with h | h
    · exact hnd.2.2 r (List.mem_flatMap.mpr ⟨op, h, hr⟩) r (List.mem_append_left _ hro) rfl
    · exact hnd.2.1.2.2 r hro r (List.mem_flatMap.mpr ⟨op, h, hr⟩) rfl
  have hin : o.Inside Q := fun r hr => List.mem_toFinset.mpr hr
  have hio : ∀ op ∈ seg C1 k, op.Inside Q ∨ op.Outside Q := by
    intro op hop
    rw [hAB] at hop
    rcases List.mem_append.mp hop with h | h
    · exact Or.inr (hout op (List.mem_append_left _ h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hin
      · exact Or.inr (hout op (List.mem_append_right _ h))
  have hins : insideOps Q (seg C1 k) = [o] := by
    rw [hAB]
    simp only [insideOps, List.filter_append, List.filter_cons]
    rw [show A.filter _ = [] from filter_nil_of_outside Q A fun op h => hout op (List.mem_append_left _ h),
      show B.filter _ = [] from filter_nil_of_outside Q B fun op h => hout op (List.mem_append_right _ h),
      if_pos (List.all_eq_true.mpr fun r hr => decide_eq_true (hin r hr))]
    rfl
  have e0 := propPat_restrict Q _ hio v
  rw [hins] at e0
  have e : restrictP Q (propPat (seg C1 k) v) = restrictP Q (o.fwd v) := by
    rw [e0, propPat_cons]
    exact (fwd_restrict_in o Q hin v).symm
  have hqQ : q ∈ Q := List.mem_toFinset.mpr hq
  have e1 := congrFun (congrArg Prod.fst e) q
  have e2 := congrFun (congrArg Prod.snd e) q
  simp only [restrictP, proj, hqQ, if_true] at e1 e2
  exact ⟨e1, e2⟩

lemma seg_avoid (k : ℕ) (v : Pat n1 × Pat n1) (q : Fin n1)
    (hq : ∀ o ∈ seg C1 k, q ∉ o.qubits) :
    (propPat (seg C1 k) v).1 q = v.1 q ∧ (propPat (seg C1 k) v).2 q = v.2 q :=
  propPat_avoid _ q hq v

/-! ## Bitmasks on a location's qubits -/

lemma mask_eq (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i < k, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma l1OK_sound (L : LType) (h : l1OK L = true) (bx bz : ℕ) (hx : bx < 2 ^ L.nq)
    (hz : bz < 2 ^ L.nq) : (mprop L.l1 (bx, bz)).1 < 2 ^ L.nq ∧ (mprop L.l1 (bx, bz)).2 < 2 ^ L.nq ∧
      mprop L.l1 (mprop L.l1 (bx, bz)) = (bx, bz) := by
  simp only [l1OK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h bx hx bz hz
  exact ⟨h1, h2, h3⟩

lemma ok_l1 (o : Op n1) : l1OK (ltypeOf o) = true := by
  have h := ltypeOf_ok o
  simp only [LType.ok, Bool.and_eq_true] at h
  exact h.2

/-- the bits of a pattern pair on a location -/
def bits2 (o : Op n1) (v : Pat n1 × Pat n1) : ℕ × ℕ := (bitsOf o.qubits v.1, bitsOf o.qubits v.2)

lemma zb_ite' (b : Bool) : (if b = true then (1 : ZMod 2) else 0) = zb b := by cases b <;> rfl

lemma pull_bits (o : Op n1) (v : Pat n1 × Pat n1) :
    pullP (N := n1) (o.qubits.map Fin.val) o.qubits.length v = mPP o.qubits.length (bits2 o v) := by
  have hg : ∀ i : Fin o.qubits.length, (gat (o.qubits.map Fin.val) i.val : Fin n1) = o.qubits[i] := by
    intro i
    apply Fin.ext
    simp [gat, List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt (o.qubits[i]).isLt]
  simp only [pullP, mPP, bits2]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp only [toPat, hg, bitsOf_bit _ _ _ i.isLt, zb_ite',
    zb_decide] <;> rfl

lemma mPP_inj (m a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) (h : toPat m a = toPat m b) : a = b := by
  refine mask_eq m a b ha hb fun i hi => ?_
  have := congrFun h ⟨i, hi⟩
  simp only [toPat] at this
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

lemma loc_bits_gen (o : Op n1) (x : OpN) [NeZero o.qubits.length] (hl1 : (ltypeOf o).l1 = [x])
    (hnq : (ltypeOf o).nq = o.qubits.length)
    (hplace : o = placeOp (o.qubits.map Fin.val) (x.loc o.qubits.length))
    (hinj : InjOn (N := n1) (o.qubits.map Fin.val) o.qubits.length)
    (hidx : ∀ i ∈ x.idx, i < o.qubits.length) (v : Pat n1 × Pat n1) :
    bits2 o (o.fwd v) = mprop (ltypeOf o).l1 (bits2 o v) := by
  have hlt : ∀ y : Pat n1, bitsOf o.qubits y < 2 ^ o.qubits.length := fun y => bitsOf_lt _ _
  obtain ⟨r1, r2, _⟩ := l1OK_sound _ (ok_l1 o) _ _ (by rw [hnq]; exact hlt v.1)
    (by rw [hnq]; exact hlt v.2)
  rw [hnq] at r1 r2
  have key : mPP o.qubits.length (bits2 o (o.fwd v)) =
      mPP o.qubits.length (mprop (ltypeOf o).l1 (bits2 o v)) := by
    have hf : o.fwd v = (placeOp (o.qubits.map Fin.val) (x.loc o.qubits.length)).fwd v :=
      congrArg (fun op => Op.fwd op v) hplace
    rw [← pull_bits, hl1, mprop, List.foldl_cons, List.foldl_nil, ← mstep_sound _ x hidx,
      ← pull_bits, hf, relabel_fwd _ hinj]
  have k1 := congrArg Prod.fst key
  have k2 := congrArg Prod.snd key
  simp only [mPP] at k1 k2
  exact Prod.ext (mPP_inj _ _ _ (hlt _) r1 k1) (mPP_inj _ _ _ (hlt _) r2 k2)

lemma fin_ofNat_val (q : Fin n1) : (Fin.ofNat n1 q.val : Fin n1) = q :=
  Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt])

/-- **The location's operation on bitmasks.** -/
lemma loc_bits (o : Op n1) (hC : ∀ c t, o = .cx c t → c ≠ t) (v : Pat n1 × Pat n1) :
    bits2 o (o.fwd v) = mprop (ltypeOf o).l1 (bits2 o v) := by
  have inj1 : ∀ q : Fin n1, InjOn (N := n1) ([q].map Fin.val) 1 := fun q i j _ => Fin.ext (by omega)
  cases o with
  | prepZ q =>
    haveI : NeZero ((Op.prepZ q).qubits.length) := ⟨by simp [Op.qubits]⟩
    exact loc_bits_gen _ (.pZ 0) rfl rfl (by simp [placeOp, OpN.loc, Op.qubits, gat, fin_ofNat_val])
      (inj1 q) (by simp [OpN.idx, Op.qubits]) v
  | prepX q =>
    haveI : NeZero ((Op.prepX q).qubits.length) := ⟨by simp [Op.qubits]⟩
    exact loc_bits_gen _ (.pX 0) rfl rfl (by simp [placeOp, OpN.loc, Op.qubits, gat, fin_ofNat_val])
      (inj1 q) (by simp [OpN.idx, Op.qubits]) v
  | measZ q =>
    haveI : NeZero ((Op.measZ q).qubits.length) := ⟨by simp [Op.qubits]⟩
    exact loc_bits_gen _ (.mZ 0) rfl rfl (by simp [placeOp, OpN.loc, Op.qubits, gat, fin_ofNat_val])
      (inj1 q) (by simp [OpN.idx, Op.qubits]) v
  | measX q =>
    haveI : NeZero ((Op.measX q).qubits.length) := ⟨by simp [Op.qubits]⟩
    exact loc_bits_gen _ (.mX 0) rfl rfl (by simp [placeOp, OpN.loc, Op.qubits, gat, fin_ofNat_val])
      (inj1 q) (by simp [OpN.idx, Op.qubits]) v
  | cx c t =>
    have hct := hC c t rfl
    haveI : NeZero ((Op.cx c t).qubits.length) := ⟨by simp [Op.qubits]⟩
    refine loc_bits_gen _ (.cx 0 1) rfl rfl ?_ ?_ (by simp [OpN.idx, Op.qubits]) v
    · simp [placeOp, OpN.loc, Op.qubits, gat, fin_ofNat_val]
    · intro i j h
      have hv := congrArg Fin.val h
      simp only [gat, Op.qubits, List.map_cons, List.map_nil, Fin.val_ofNat] at hv
      have hcv : c.val ≠ t.val := fun e => hct (Fin.ext e)
      apply Fin.ext
      have hi := i.isLt; have hj := j.isLt
      simp only [Op.qubits, List.length_cons, List.length_nil] at hi hj
      interval_cases (i : ℕ) <;> interval_cases (j : ℕ) <;>
        simp_all [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt t.isLt]
  | idle q =>
    simp [bits2, ltypeOf, LT_id, mprop, Op.fwd, Op.fx, Op.fz]

/-! ## Preparations, liveness, locations -/

lemma opsOf1_split (k : ℕ) (hk : k < C1.ticks.length) :
    opsOf C1 = ops1B C1 k ++ C1.ticks[k] ++ (C1.ticks.drop (k + 1)).flatten := by
  rw [← ops1B_succ C1 k hk, ops1B, opsOf, ← List.flatten_append, List.take_append_drop]

lemma tickOps_get (k : ℕ) (hk : k < C1.ticks.length) : tickOps C1 k = C1.ticks[k] := by
  simp [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- **Preparations.** -/
lemma prep_kind (hPF1 : PrepFirst (opsOf C1)) (k : ℕ) (hk : k < C1.ticks.length) (z : Pat n1)
    (hV : C1.Valid) (q : Fin n1) :
    (Op.prepZ q ∈ C1.ticks[k] →
      (propPat (seg C1 k) (propPat (ops1B C1 k) (0, z))).1 q = 0) ∧
    (Op.prepX q ∈ C1.ticks[k] →
      (propPat (seg C1 k) (propPat (ops1B C1 k) (0, z))).2 q = 0) := by
  have hfresh : ∀ o ∈ C1.ticks[k], o.isPrep = true → q ∈ o.qubits →
      (propPat (ops1B C1 k) (0, z)).1 q = 0 := by
    intro o ho hp hq
    obtain ⟨A, B, hAB⟩ := List.append_of_mem ho
    have hs := opsOf1_split C1 k hk
    rw [hAB] at hs
    have hav : ∀ op ∈ ops1B C1 k, q ∉ op.qubits := fun op hop =>
      hPF1 (ops1B C1 k ++ A) o (B ++ (C1.ticks.drop (k + 1)).flatten) (by rw [hs]; simp) hp q hq op
        (List.mem_append_left _ hop)
    rw [(propPat_avoid _ q hav _).1]; rfl
  have hseg : ∀ o ∈ C1.ticks[k], o ∈ seg C1 k := fun o ho => by
    unfold seg; rw [tickOps_get C1 k hk]; exact List.mem_append_left _ ho
  constructor
  · intro ho
    rw [(seg_local C1 hV k hk _ (hseg _ ho) _ q (by simp [Op.qubits])).1]
    simp only [Op.fwd, Op.fx]
    exact hfresh _ ho rfl (by simp [Op.qubits])
  · intro ho
    rw [(seg_local C1 hV k hk _ (hseg _ ho) _ q (by simp [Op.qubits])).2]
    simp only [Op.fwd, Op.fz, Function.update_self]
    exact hfresh _ ho rfl (by simp [Op.qubits])

/-- the inputs of a location that is not a preparation are live -/
lemma live_in (hV : C1.Valid) (k : ℕ) (hk : k < C1.ticks.length) (o : Op n1) (ho : o ∈ seg C1 k)
    (hp : o.isPrep = false) (q : Fin n1) (hq : q ∈ o.qubits) : live1 C1 k q := by
  unfold seg at ho
  rcases List.mem_append.mp ho with h | h
  · rw [tickOps_get C1 k hk] at h
    have hmem : (C1.ticks[k], k) ∈ C1.ticks.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [hk]
    obtain ⟨h1, h2⟩ := hV.2.2.2 _ hmem o h q hq
    exact ⟨h1 hp, h2⟩
  · simp only [Circuit.idles, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨r, ⟨_, h1, h2, _⟩, rfl⟩ := h
    simp only [Op.qubits, List.mem_singleton] at hq
    subst hq
    exact ⟨h1, h2⟩

lemma preppedBefore_succ (k : ℕ) (hk : k < C1.ticks.length) :
    C1.preppedBefore (k + 1) = C1.preppedBefore k ++
      (C1.ticks[k].filter Op.isPrep).flatMap Op.qubits := by
  unfold Circuit.preppedBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
    List.flatten_singleton, List.filter_append, List.flatMap_append]

lemma measuredBefore_succ (k : ℕ) (hk : k < C1.ticks.length) :
    C1.measuredBefore (k + 1) = C1.measuredBefore k ++
      (C1.ticks[k].filter Op.isMeas).flatMap Op.qubits := by
  unfold Circuit.measuredBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
    List.flatten_singleton, List.filter_append, List.flatMap_append]

/-- a qubit live after tick `k` is on a location of tick `k` that is not a measurement -/
lemma live_next (k : ℕ) (hk : k < C1.ticks.length) (q : Fin n1) (hq : live1 C1 (k + 1) q) :
    ∃ o ∈ seg C1 k, q ∈ o.qubits ∧ o.isMeas = false := by
  obtain ⟨hp, hm⟩ := hq
  rw [preppedBefore_succ C1 k hk, List.mem_append] at hp
  rw [measuredBefore_succ C1 k hk, List.mem_append, not_or] at hm
  have hseg : ∀ o ∈ C1.ticks[k], o ∈ seg C1 k := fun o ho => by
    unfold seg; rw [tickOps_get C1 k hk]; exact List.mem_append_left _ ho
  by_cases ht : q ∈ Circuit.touched C1.ticks[k]
  · obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp ht
    refine ⟨o, hseg o ho, hqo, ?_⟩
    by_contra hmeas
    exact hm.2 (List.mem_flatMap.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simpa using hmeas⟩, hqo⟩)
  · rcases hp with hp | hp
    · refine ⟨.idle q, ?_, by simp [Op.qubits], rfl⟩
      unfold seg
      refine List.mem_append_right _ ?_
      simp only [Circuit.idles, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨q, ⟨List.mem_finRange q, hp, hm.1, ?_⟩, rfl⟩
      rw [tickOps_get C1 k hk]; exact ht
    · obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp hp
      exact absurd (List.mem_flatMap.mpr ⟨o, (List.mem_filter.mp ho).1, hqo⟩) ht

lemma locate_fst (e : ℕ) (os : List (Op n1)) : (locate n1 e os).map Prod.fst = os := by
  induction os generalizing e with
  | nil => rfl
  | cons o os ih => simp [locate, ih]

lemma macroLocs_fst (e : ℕ) (L : List (List (Op n1))) (k : ℕ) (hk : k < L.length) :
    ((macroLocs n1 e L)[k]'(by rw [macroLocs_length]; exact hk)).map Prod.fst = L[k] := by
  induction L generalizing e k with
  | nil => simp at hk
  | cons os rest ih =>
    cases k with
    | zero => simp [macroLocs, locate_fst]
    | succ k => simp only [macroLocs, List.getElem_cons_succ]; exact ih _ k (by simpa using hk)

end L2

end Q

end FTQC
