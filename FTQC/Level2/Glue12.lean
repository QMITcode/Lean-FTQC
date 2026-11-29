/-
# Level 2: the structure of regions and error-correction windows

* `loc_decomp`: every location of a circuit is position `i` of the segment of some tick `t`.
* `rec_unique`: a level-2 location lies in the region of at most one level-1 location.
* `winA_rec`, `winB_rec`: the windows of an EC part lie in the region of their location.
* `ec_unique`: a level-2 location lies in the windows of at most one EC part.
* `feeder`: every input block of a level-1 location is the output block of an EC part of the
  location acting on that qubit one tick earlier.
-/
import FTQC.Level2.Glue11
import FTQC.Level2.Glue7

namespace FTQC

namespace Q

namespace L2

open Finset

section gen

variable {N : ℕ} [NeZero N]

lemma loc_decomp (C : Circuit N) (k : ℕ) (hk : k < C.locs.length) :
    ∃ t < C.ticks.length, ∃ i, ∃ hi : i < (seg C t).length,
      k = segOff C t + i ∧ C.locs.get ⟨k, hk⟩ = (seg C t)[i] := by
  classical
  have e : C.locs.length = segOff C C.ticks.length := by rw [locs_eq_segs, segsLen]
  have hl : 0 < C.ticks.length := by
    rcases Nat.eq_zero_or_pos C.ticks.length with h | h
    · rw [h] at e; simp only [segOff] at e; omega
    · exact h
  have hex : ∃ t, k < segOff C (t + 1) := ⟨C.ticks.length - 1, by
    rw [show C.ticks.length - 1 + 1 = C.ticks.length by omega]; omega⟩
  have ht1 : k < segOff C (Nat.find hex + 1) := Nat.find_spec hex
  have htl : Nat.find hex < C.ticks.length := by
    have := Nat.find_min' hex (show k < segOff C (C.ticks.length - 1 + 1) by
      rw [show C.ticks.length - 1 + 1 = C.ticks.length by omega]; omega)
    omega
  have hlo : segOff C (Nat.find hex) ≤ k := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simp [segOff]
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this; omega
  rw [show segOff C (Nat.find hex + 1) = segOff C (Nat.find hex) + (seg C (Nat.find hex)).length
    from rfl] at ht1
  refine ⟨Nat.find hex, htl, k - segOff C (Nat.find hex), by omega, by omega, ?_⟩
  obtain ⟨h', hget⟩ := loc_index C (Nat.find hex) (k - segOff C (Nat.find hex)) htl (by omega)
  rw [← hget]
  exact congrArg _ (Fin.ext (by simp only; omega))

/-- the tick and position of a location in a window -/
lemma win_pos (C : Circuit N) (a b : ℕ) (S : ℕ → Finset (Fin N)) (ℓ : ℕ) (h : inWin C a b S ℓ) :
    ∃ s r, ∃ hr : r < (seg C s).length, ℓ = segOff C s + r ∧
      ∃ j < b, s = a + j ∧ ((seg C s)[r]).Inside (S j) := by
  obtain ⟨j, hj, r, hr, hℓ, hin⟩ := h
  exact ⟨a + j, r, hr, hℓ, j, hj, rfl, hin⟩

lemma op_ne' (op : Op N) : ∃ q, q ∈ op.qubits := by
  cases op <;> simp [Op.qubits]

end gen

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma mls_fst (t : ℕ) (ht : t < C1.ticks.length) :
    ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).map Prod.fst = seg C1 t := by
  show ((macroLocs n1 0 (macroList C1))[t]'_).map Prod.fst = _
  rw [macroLocs_fst 0 (macroList C1) t (by simp [macroList]; exact ht)]
  simp [macroList, seg, tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

lemma mls_len (t : ℕ) (ht : t < C1.ticks.length) :
    ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length = (seg C1 t).length := by
  rw [← mls_fst C1 t ht, List.length_map]

lemma mls_get (t : ℕ) (ht : t < C1.ticks.length) (i : ℕ) (hi : i < (seg C1 t).length) :
    (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]'(by rw [mls_len C1 t ht]; exact hi)).1 =
      (seg C1 t)[i] := by
  have e := List.getElem_of_eq (mls_fst C1 t ht)
    (show i < (((MLs C1)[t]'(by rw [MLs_length]; exact ht)).map Prod.fst).length by
      rw [List.length_map, mls_len C1 t ht]; exact hi)
  rw [List.getElem_map] at e
  exact e

lemma img_disj_idx (G : List (Op n1 × ℕ)) (hG : DJ (N := concN C1) G) (i j : ℕ) (hi : i < G.length)
    (hj : j < G.length) (hij : i ≠ j) (Q : Fin (concN C1)) (hQ : Q ∈ imgOf G[i]) :
    Q ∉ imgOf G[j] := by
  have hAB : G = G.take i ++ G[i] :: G.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hy : G[j] ∈ G.take i ++ G.drop (i + 1) := by
    rcases Nat.lt_or_gt_of_ne hij.symm with h | h
    · exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)
    · refine List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨j - (i + 1), by simp; omega, ?_⟩)
      simp only [List.getElem_drop]
      congr 1; omega
  exact img_disj G hG _ _ G[i] hAB G[j] hy Q hQ

/-- a location of the region, with its tick and position -/
lemma rec_pos (t : ℕ) (p : Op n1 × ℕ) (ℓ : ℕ) (h : inRec C1 t p ℓ) :
    ∃ s r, ∃ hr : r < (seg (conc C1) s).length, ℓ = segOff (conc C1) s + r ∧
      ∃ j < 16, s = 16 * t + j ∧ ((seg (conc C1) s)[r]).Inside (imgOf (N := concN C1) p) := by
  obtain ⟨j, hj, r, hr, hℓ, hin⟩ := h
  exact ⟨16 * t + j, r, hr, hℓ, j, hj, rfl, hin⟩

/-- **The regions are disjoint.** -/
theorem rec_idx (F : L2Facts C1) (t t2 : ℕ) (ht : t < C1.ticks.length) (ht2 : t2 < C1.ticks.length)
    (i i2 : ℕ) (hi : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length)
    (hi2 : i2 < ((MLs C1)[t2]'(by rw [MLs_length]; exact ht2)).length) (ℓ : ℕ)
    (h1 : inRec C1 t (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]) ℓ)
    (h2 : inRec C1 t2 (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]) ℓ) :
    t = t2 ∧ i = i2 := by
  obtain ⟨s1, r1, hr1, e1, j1, hj1, hs1, hin1⟩ := rec_pos C1 t _ ℓ h1
  obtain ⟨s2, r2, hr2, e2, j2, hj2, hs2, hin2⟩ := rec_pos C1 t2 _ ℓ h2
  obtain ⟨hs, hr⟩ := segOff_inj (conc C1) hr1 hr2 (e1.symm.trans e2)
  subst hs hr
  have htt : t = t2 := by omega
  subst htt
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  obtain ⟨q, hq⟩ := op_ne' ((seg (conc C1) s1)[r1])
  exact img_disj_idx C1 _ (F.hDJ _ (List.getElem_mem hkM)) i i2 hi hi2 hne q (hin1 q hq) (hin2 q hq)

lemma rec_mem (F : L2Facts C1) (t t2 : ℕ) (ht : t < C1.ticks.length) (ht2 : t2 < C1.ticks.length)
    (p p2 : Op n1 × ℕ) (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht))
    (hp2 : p2 ∈ (MLs C1)[t2]'(by rw [MLs_length]; exact ht2)) (ℓ : ℕ)
    (h1 : inRec C1 t p ℓ) (h2 : inRec C1 t2 p2 ℓ) : t = t2 ∧ p = p2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hp2
  obtain ⟨rfl, rfl⟩ := rec_idx C1 F t t2 ht ht2 i i2 hi hi2 ℓ h1 h2
  exact ⟨rfl, rfl⟩

/-! ## The windows of an EC part -/

/-- `ℓ` lies in a window of the EC part `(off, s)` of `p'` in macro step `t'` -/
def inEC (t' : ℕ) (p' : Op n1 × ℕ) (off s : ℕ) (ℓ : ℕ) : Prop :=
  inWin (conc C1) (16 * t') 13 (fun _ => img (N := concN C1) (compMap (mapOf p') (mapA s)) SA.m) ℓ ∨
  inWin (conc C1) (16 * t' + 13) 3
    (fun _ => img (N := concN C1) (compMap (mapOf p') (mapB off s)) SB.m) ℓ

lemma sub_local_A (p : Op n1 × ℕ) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf p.1)
    (q : Fin (concN C1)) (hq : q ∈ img (N := concN C1) (compMap (mapOf p) (mapA s)) SA.m) :
    ∃ x, s ≤ x ∧ x < s + 22 ∧ ∃ hx : x < (ltypeOf p.1).m, q = gat (mapOf p) x := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  have hlA : SA.m ≤ (mapA s).length := by rw [mapA_len]
  rw [← gat_comp (mapOf p) (mapA s) SA.m hlA (mapA_lt p.1 off s hpart) i.val i.isLt]
  have hSA : SA.m = 22 := rfl
  have hi := i.isLt
  have hlt := mapA_lt p.1 off s hpart i.val i.isLt
  have e : (gat (N := (ltypeOf p.1).m) (mapA s) i.val).val = s + i.val := by
    simp only [gat, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hlt, mapA, gd_mr, if_pos (by omega)]
  refine ⟨s + i.val, by omega, by omega, by rw [← e]; exact Fin.isLt _, by rw [e]⟩

lemma sub_local_B (p : Op n1 × ℕ) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf p.1)
    (q : Fin (concN C1)) (hq : q ∈ img (N := concN C1) (compMap (mapOf p) (mapB off s)) SB.m) :
    ∃ x, ((off ≤ x ∧ x < off + 7) ∨ (s ≤ x ∧ x < s + 22)) ∧ ∃ hx : x < (ltypeOf p.1).m,
      q = gat (mapOf p) x := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  have hlB : SB.m ≤ (mapB off s).length := by rw [mapB_len]
  rw [← gat_comp (mapOf p) (mapB off s) SB.m hlB (mapB_lt p.1 off s hpart) i.val i.isLt]
  have hSB : SB.m = 29 := rfl
  have hi := i.isLt
  have hlt := mapB_lt p.1 off s hpart i.val i.isLt
  have e : (gat (N := (ltypeOf p.1).m) (mapB off s) i.val).val =
      if i.val < 7 then off + i.val else s + (i.val - 7) := by
    simp only [gat, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hlt, mapB, gd_app, gd_mr, gd_mr]
    simp only [List.length_map, List.length_range]
    split_ifs <;> omega
  refine ⟨if i.val < 7 then off + i.val else s + (i.val - 7), ?_, by rw [← e]; exact Fin.isLt _,
    by rw [e]⟩
  split_ifs <;> omega

lemma sub_img (p : Op n1 × ℕ) (ms : List ℕ) (k : ℕ) (hl : k ≤ ms.length)
    (h2 : ∀ i < k, ms.getD i 0 < (ltypeOf p.1).m) (q : Fin (concN C1))
    (hq : q ∈ img (N := concN C1) (compMap (mapOf p) ms) k) : q ∈ imgOf (N := concN C1) p := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  rw [← gat_comp (mapOf p) ms k hl h2 i.val i.isLt]
  exact Finset.mem_image.mpr ⟨_, mem_univ _, rfl⟩

/-- **The windows of an EC part lie in the region of its location.** -/
lemma ec_rec (t' : ℕ) (p' : Op n1 × ℕ) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf p'.1) (ℓ : ℕ)
    (h : inEC C1 t' p' off s ℓ) : inRec C1 t' p' ℓ := by
  have hlA : SA.m ≤ (mapA s).length := by rw [mapA_len]
  have hlB : SB.m ≤ (mapB off s).length := by rw [mapB_len]
  rcases h with h | h
  · obtain ⟨j, hj, r, hr, hℓ, hin⟩ := h
    exact ⟨j, by omega, r, hr, hℓ, fun q hq =>
      sub_img C1 p' _ _ hlA (mapA_lt p'.1 off s hpart) q (hin q hq)⟩
  · obtain ⟨j, hj, r, hr, hℓ, hin⟩ := h
    have e : 16 * t' + 13 + j = 16 * t' + (13 + j) := by omega
    revert hr hℓ hin
    rw [e]
    intro hr hℓ hin
    exact ⟨13 + j, by omega, r, hr, hℓ, fun q hq =>
      sub_img C1 p' _ _ hlB (mapB_lt p'.1 off s hpart) q (hin q hq)⟩

/-- the position of a location of an EC window, and a local qubit of the part under it -/
lemma ec_local (t' : ℕ) (p' : Op n1 × ℕ) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf p'.1) (ℓ : ℕ)
    (h : inEC C1 t' p' off s ℓ) :
    ∃ s0 r, ∃ hr : r < (seg (conc C1) s0).length, ℓ = segOff (conc C1) s0 + r ∧
      ∀ q ∈ ((seg (conc C1) s0)[r]).qubits, ∃ x, ((off ≤ x ∧ x < off + 7) ∨ (s ≤ x ∧ x < s + 22)) ∧
        ∃ hx : x < (ltypeOf p'.1).m, q = gat (mapOf p') x := by
  rcases h with h | h
  · obtain ⟨s0, r, hr, hℓ, j, _, _, hin⟩ := win_pos (conc C1) _ _ _ ℓ h
    refine ⟨s0, r, hr, hℓ, fun q hq => ?_⟩
    obtain ⟨x, h1, h2, hx, e⟩ := sub_local_A C1 p' off s hpart q (hin q hq)
    exact ⟨x, Or.inr ⟨h1, h2⟩, hx, e⟩
  · obtain ⟨s0, r, hr, hℓ, j, _, _, hin⟩ := win_pos (conc C1) _ _ _ ℓ h
    exact ⟨s0, r, hr, hℓ, fun q hq => sub_local_B C1 p' off s hpart q (hin q hq)⟩

lemma part_eq (o : Op n1) (a b : ℕ × ℕ) (ha : a ∈ ecPartsOf o) (hb : b ∈ ecPartsOf o) (x : ℕ)
    (hxa : (a.1 ≤ x ∧ x < a.1 + 7) ∨ (a.2 ≤ x ∧ x < a.2 + 22))
    (hxb : (b.1 ≤ x ∧ x < b.1 + 7) ∨ (b.2 ≤ x ∧ x < b.2 + 22)) : a = b := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at ha hb
  all_goals first
    | (subst ha; subst hb; rfl)
    | (rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (simp at hxa hxb; omega))
    | exact absurd ha (by simp)

/-- **A location lies in the windows of at most one EC part.** -/
theorem ec_unique (F : L2Facts C1) (t' : ℕ) (ht' : t' < C1.ticks.length) (p1 p2 : Op n1 × ℕ)
    (hp1 : p1 ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht'))
    (hp2 : p2 ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht')) (a b : ℕ × ℕ)
    (ha : a ∈ ecPartsOf p1.1) (hb : b ∈ ecPartsOf p2.1) (ℓ : ℕ)
    (h1 : inEC C1 t' p1 a.1 a.2 ℓ) (h2 : inEC C1 t' p2 b.1 b.2 ℓ) : p1 = p2 ∧ a = b := by
  have hpp := (rec_mem C1 F t' t' ht' ht' p1 p2 hp1 hp2 ℓ (ec_rec C1 t' p1 a.1 a.2 ha ℓ h1)
    (ec_rec C1 t' p2 b.1 b.2 hb ℓ h2)).2
  subst hpp
  refine ⟨rfl, ?_⟩
  obtain ⟨s1, r1, hr1, e1, hl1⟩ := ec_local C1 t' p1 a.1 a.2 ha ℓ h1
  obtain ⟨s2, r2, hr2, e2, hl2⟩ := ec_local C1 t' p1 b.1 b.2 hb ℓ h2
  obtain ⟨hs, hr⟩ := segOff_inj (conc C1) hr1 hr2 (e1.symm.trans e2)
  subst hs hr
  obtain ⟨q, hq⟩ := op_ne' ((seg (conc C1) s1)[r1])
  obtain ⟨x1, hx1, hm1, eq1⟩ := hl1 q hq
  obtain ⟨x2, hx2, hm2, eq2⟩ := hl2 q hq
  have hkM : t' < (MLs C1).length := by rw [MLs_length]; exact ht'
  have hinj := inj_of_DJ _ (F.hDJ _ (List.getElem_mem hkM)) p1 hp1
  have := hinj ⟨x1, hm1⟩ ⟨x2, hm2⟩ (eq1.symm.trans eq2)
  simp only [Fin.mk.injEq] at this
  subst this
  exact part_eq p1.1 a b ha hb x1 hx1 hx2

end L2

end Q

end FTQC
