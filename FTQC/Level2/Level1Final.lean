/-
# Level 2: the level-1 decoder on a frame with one main insertion

At a preparation, part of an insertion is absorbed by the prepared state: Z after `prepZ`,
X after `prepX` (the *trivial sector*). `mainPart` keeps the rest. `trivOK` checks, at every
preparation, that the trivial sector has no effect on the detector values (kernel check at
level 1). `level1_good`: if the main parts of the insertions sit on at most one location, the
level-1 decoder returns `ans` (from `chkF_sound`, as `good_single'`).
-/
import FTQC.Level2.Cuts

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n : ℕ}

/-- the main part of an insertion at a location -/
def mainPart : Op n → Pat n × Pat n → Pat n × Pat n
  | .prepZ _, v => (v.1, 0)
  | .prepX _, v => (0, v.2)
  | _, v => v

/-- the trivial sectors at preparations change no detector value -/
def trivOK (n : ℕ) (L : List (Op n)) (rows : List ℕ) : Bool :=
  (List.range L.length).all fun k => match L[k]? with
    | some (.prepZ q) => detBitsN n rows (iterN (L.drop (k + 1)) (0, 2 ^ q.val, false)).1 == 0
    | some (.prepX q) => detBitsN n rows (iterN (L.drop (k + 1)) (2 ^ q.val, 0, false)).1 == 0
    | _ => true

lemma frame_sum (C : Circuit n) (σ : ℕ → Pat n × Pat n) (hσ : ∀ k, C.locs.length ≤ k → σ k = 0) :
    frame C σ 0 C.locs.length = ∑ k ∈ range C.locs.length, propFrom C k (σ k) := by
  have hdec : σ = ∑ k ∈ range C.locs.length, fun j => if j = k then σ k else 0 := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : j < C.locs.length
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (mem_range.mpr hj) h
    · rw [hσ j (by omega)]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have : j ≠ k := by intro h; subst h; exact hj (mem_range.mp hk)
      simp [this]
  conv_lhs => rw [hdec]
  generalize range C.locs.length = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact frame_zero_zero C _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      show (0 : Pat n × Pat n) = 0 + 0 from (add_zero 0).symm, frame_add]
    rfl

lemma detBits_sum_zero {ι : Type*} [DecidableEq ι] (rows : List ℕ) (s : Finset ι) (f : ι → Pat n)
    (h : ∀ i ∈ s, detBits rows (f i) = 0) : detBits rows (∑ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact detBits_zero rows
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, detBits_add, h a (by simp), ih fun i hi => h i (by simp [hi]),
      Nat.zero_xor]

lemma single_or_zero (q : Fin n) (x : Pat n) (hx : x ∈ supported ({q} : Finset (Fin n))) :
    x = 0 ∨ x = single q := by
  simp only [supported, mem_filter, mem_univ, true_and, mem_singleton] at hx
  rcases z2_cases (x q) with h | h
  · left; funext i; by_cases hi : i = q
    · subst hi; exact h
    · exact hx i hi
  · right; funext i; by_cases hi : i = q
    · subst hi; simp [single, h]
    · simp [single, Pi.single_apply, hi, hx i hi]

/-- **The level-1 decoder with one main insertion.** -/
theorem level1_good (C : Circuit n) (hC : CXOk C) (rows : List ℕ) (G : ℕ → ℕ) (ans : ℕ)
    (hs : (chkF n rows G ans C.locs).1 = true) (h0 : G 0 = ans)
    (htriv : trivOK n C.locs rows = true) (δ : ℕ → Pat n × Pat n) (hδ : SuppLocs C δ)
    (hδ0 : ∀ k, C.locs.length ≤ k → δ k = 0)
    (hm : ∀ k k' (hk : k < C.locs.length) (hk' : k' < C.locs.length),
      mainPart (C.locs.get ⟨k, hk⟩) (δ k) ≠ 0 → mainPart (C.locs.get ⟨k', hk'⟩) (δ k') ≠ 0 →
        k = k') :
    G (detBits rows (frame C δ 0 C.locs.length).1) = ans := by
  set L := C.locs.length
  let δm : ℕ → Pat n × Pat n := fun k => if h : k < L then mainPart (C.locs.get ⟨k, h⟩) (δ k) else 0
  let δt : ℕ → Pat n × Pat n := fun k => δ k + δm k
  have hsplit : δ = δm + δt := by
    funext k; simp only [δt, Pi.add_apply]
    rw [show δm k + (δ k + δm k) = δ k + (δm k + δm k) by abel,
      show δm k + δm k = 0 by ext <;> simp [z2_add_self], add_zero]
  have hfr : frame C δ 0 L = frame C δm 0 L + frame C δt 0 L := by
    rw [hsplit, show (0 : Pat n × Pat n) = 0 + 0 from (add_zero 0).symm, frame_add]; rfl
  -- the trivial sector
  have htz : detBits rows (frame C δt 0 L).1 = 0 := by
    rw [frame_sum C δt (fun k hk => by simp [δt, δm, hδ0 k hk, show ¬ k < L by omega]),
      Prod.fst_sum]
    refine detBits_sum_zero rows _ _ fun k hk => ?_
    have hkl := mem_range.mp hk
    have hsk := hδ k hkl
    have hall := List.all_eq_true.mp htriv k (List.mem_range.mpr hkl)
    have hget : C.locs[k]? = some (C.locs.get ⟨k, hkl⟩) := by simp
    rw [hget] at hall
    generalize hop : C.locs.get ⟨k, hkl⟩ = op at hall hsk
    have hδt : δt k = δ k + mainPart op (δ k) := by
      show δ k + δm k = _
      simp only [δm, hop]
      rw [dif_pos (show k < L from hkl)]
    rw [hδt]
    cases op with
    | prepZ q =>
      simp only [mainPart]
      have hz : δ k + ((δ k).1, 0) = (0, (δ k).2) := by ext <;> simp [z2_add_self]
      rw [hz]
      have hq : (δ k).2 ∈ supported ({q} : Finset (Fin n)) := by simpa [Op.qubits] using hsk.2
      rcases single_or_zero q _ hq with h | h
      · rw [h, show ((0 : Pat n), (0 : Pat n)) = 0 from rfl]
        unfold propFrom; simp only [ite_self]; rw [frame_zero_zero]; exact detBits_zero rows
      · rw [h, ← toPat_zero, ← toPat_pow, propFrom_eq C k hkl, toPP, detBits_toPat]
        simpa using hall
    | prepX q =>
      simp only [mainPart]
      have hz : δ k + (0, (δ k).2) = ((δ k).1, 0) := by ext <;> simp [z2_add_self]
      rw [hz]
      have hq : (δ k).1 ∈ supported ({q} : Finset (Fin n)) := by simpa [Op.qubits] using hsk.1
      rcases single_or_zero q _ hq with h | h
      · rw [h, show ((0 : Pat n), (0 : Pat n)) = 0 from rfl]
        unfold propFrom; simp only [ite_self]; rw [frame_zero_zero]; exact detBits_zero rows
      · rw [h, ← toPat_zero, ← toPat_pow, propFrom_eq C k hkl, toPP, detBits_toPat]
        simpa using hall
    | _ =>
      simp only [mainPart]
      rw [show δ k + δ k = 0 by ext <;> simp [z2_add_self]]
      unfold propFrom; simp only [ite_self]; rw [frame_zero_zero]; exact detBits_zero rows
  rw [hfr, Prod.fst_add, detBits_add, htz, Nat.xor_zero]
  -- the main sector: at most one location
  by_cases hex : ∃ k, ∃ hk : k < L, mainPart (C.locs.get ⟨k, hk⟩) (δ k) ≠ 0
  · obtain ⟨k, hk, hne⟩ := hex
    have hδm : δm = fun j => if j = k then δm k else 0 := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · rw [if_neg hj]
        simp only [δm]
        split_ifs with hjl
        · by_contra hc
          exact hj (hm j k hjl hk hc hne)
        · rfl
    have hU : (frame C δm 0 L).1 = (propPat (C.locs.drop (k + 1)) (δm k)).1 := by
      rw [hδm]
      have := propFrom_eq_pat C k hk (δm k)
      unfold propFrom at this
      rw [this]; simp
    rw [hU]
    have hsk := hδ k hk
    have hsupp : (δm k).1 ∈ supported (C.locs.get ⟨k, hk⟩).qubits.toFinset ∧
        (δm k).2 ∈ supported (C.locs.get ⟨k, hk⟩).qubits.toFinset := by
      simp only [δm, hk, dif_pos]
      generalize C.locs.get ⟨k, hk⟩ = op at hsk ⊢
      cases op <;> simp only [mainPart] <;>
        first | exact hsk | exact ⟨hsk.1, by simp [supported]⟩ | exact ⟨by simp [supported], hsk.2⟩
    have hops : ∀ op ∈ C.locs, ∀ c t, op = .cx c t → c ≠ t := hC
    exact chkF_sound rows G ans C.locs hops hs k hk (δm k).1 (δm k).2
      (fun j hj => by
        have := hsupp.1; simp only [supported, mem_filter, mem_univ, true_and] at this
        exact this j (by simpa using hj))
      (fun j hj => by
        have := hsupp.2; simp only [supported, mem_filter, mem_univ, true_and] at this
        exact this j (by simpa using hj))
  · have hδm : δm = fun _ => 0 := by
      funext j
      simp only [δm]
      split_ifs with hj
      · by_contra hc; exact hex ⟨j, hj, hc⟩
      · rfl
    rw [hδm, frame_zero_zero]
    simp [detBits_zero, h0]

end L2

end Q

end FTQC
