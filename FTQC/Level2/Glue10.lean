/-
# Level 2: a single fault in a region pulls back to a checked local location

`pulled_loc`: a level-2 location inside the image of the located location `p` at tick `j` of its
macro step is either one of `p`'s placed operations at local tick `j` or an idle on a local qubit
which tick `j` does not touch and the template has not measured before; in both cases the pulled
insertion is supported on an entry of `locsAt` at tick `j`.
-/
import FTQC.Level2.Glue4
import FTQC.Level2.Glue9

namespace FTQC

namespace Q

namespace L2

open Finset

lemma tick_sub {N : ℕ} (C : Circuit N) (k' k : ℕ) (h : k' < k) (hk : k ≤ C.ticks.length) :
    ∀ op ∈ tickOps C k', op ∈ (C.ticks.take k).flatten := by
  intro op hop
  unfold tickOps at hop
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hop
  refine List.mem_flatten.mpr ⟨_, List.mem_iff_getElem.mpr ⟨k', by simp; omega, ?_⟩, hop⟩
  simp

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma tpl_mem (o : Op n1) (j : ℕ) (x : OpN) (hx : x ∈ (ltypeOf o).tpl.getD j []) :
    x ∈ (ltypeOf o).tpl.flatten := by
  rw [List.getD_eq_getElem?_getD] at hx
  rcases h : (ltypeOf o).tpl[j]? with _ | tk
  · rw [h] at hx; simp at hx
  · rw [h, Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hx⟩

lemma tpl_take (o : Op n1) (j : ℕ) (x : OpN) (hx : x ∈ ((ltypeOf o).tpl.take j).flatten) :
    ∃ j' < j, x ∈ (ltypeOf o).tpl.getD j' [] := by
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hl
  simp only [List.length_take] at hj'
  refine ⟨j', by omega, ?_⟩
  rw [List.getElem_take] at hxl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hxl

lemma op_ne (op : Op N) : ∃ q, q ∈ op.qubits := by
  cases op <;> simp [Op.qubits]

/-- **A single fault in the region pulls back to a checked location.** -/
theorem pulled_loc (F : L2Facts C1) (σ : ℕ → Pat (concN C1) × Pat (concN C1))
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (jf : ℕ) (hjf : jf < 16) (rf : ℕ)
    (hrf : rf < (seg (conc C1) (16 * t + jf)).length)
    (hin : ((seg (conc C1) (16 * t + jf))[rf]).Inside (imgOf (N := concN C1) p)) :
    ∃ qs ∈ locsAt (ltypeOf p.1) jf, ∀ b,
      ((patMask (pullP (mapOf p) (ltypeOf p.1).m (σ (segOff (conc C1) (16 * t + jf) + rf)))).1.testBit b
        = true → b ∈ qs) ∧
      ((patMask (pullP (mapOf p) (ltypeOf p.1).m (σ (segOff (conc C1) (16 * t + jf) + rf)))).2.testBit b
        = true → b ∈ qs) := by
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  have hG := F.hDJ _ (List.getElem_mem hkM)
  have hinj := inj_of_DJ _ hG p hp
  have hsupp := hσs (16 * t + jf) rf hrf
  simp only [List.get_eq_getElem] at hsupp
  set op := (seg (conc C1) (16 * t + jf))[rf] with hop
  -- the support of the pulled insertion
  have key : ∀ S : List ℕ, (∀ i : Fin (ltypeOf p.1).m, gat (N := concN C1) (mapOf p) i.val ∈ op.qubits →
      i.val ∈ S) → ∀ b,
      ((patMask (pullP (mapOf p) (ltypeOf p.1).m (σ (segOff (conc C1) (16 * t + jf) + rf)))).1.testBit b
        = true → b ∈ S) ∧
      ((patMask (pullP (mapOf p) (ltypeOf p.1).m (σ (segOff (conc C1) (16 * t + jf) + rf)))).2.testBit b
        = true → b ∈ S) := by
    intro S hS b
    have one : ∀ x : Pat (concN C1), x ∈ supported op.qubits.toFinset →
        (patBits (fun i : Fin (ltypeOf p.1).m => x (gat (mapOf p) i.val))).testBit b = true → b ∈ S := by
      intro x hx hb
      by_cases hbm : b < (ltypeOf p.1).m
      · rw [patBits_bit _ _ hbm] at hb
        simp only [decide_eq_true_eq] at hb
        simp only [supported, mem_filter, mem_univ, true_and] at hx
        refine hS ⟨b, hbm⟩ ?_
        by_contra hq
        rw [hx _ (fun h => hq (List.mem_toFinset.mp h))] at hb
        exact absurd hb zero_ne_one
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (patBits_lt' _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hb
        exact absurd hb (by decide)
    exact ⟨one _ hsupp.1, one _ hsupp.2⟩
  rcases List.mem_append.mp (List.getElem_mem hrf) with h | h
  · -- one of the placed operations
    rw [tickOps_conc C1 t jf ht hjf] at h
    obtain ⟨y, hy, hopy⟩ := List.mem_flatMap.mp h
    have hyp : y = p := by
      by_contra hne
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
      have hyAB : y ∈ A ++ B := by
        rw [hAB] at hy
        rcases List.mem_append.mp hy with h1 | h1
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1 hne
          · exact List.mem_append_right _ h1
      obtain ⟨q, hq⟩ := op_ne op
      exact outside_other _ hG A B p hAB y hyAB jf _ hopy q hq (hin q hq)
    subst hyp
    simp only [tickOf, List.mem_map] at hopy
    obtain ⟨x, hx, hxe⟩ := hopy
    refine ⟨x.idx, mem_locsAt_op _ _ x hx, key _ fun i hi => ?_⟩
    rw [hop, ← hxe, qubits_toOp, List.mem_map] at hi
    obtain ⟨a, ha, hae⟩ := hi
    have hal := ((ok_ops y.1).2 x (tpl_mem y.1 jf x hx)).1 a ha
    have := hinj ⟨a, hal⟩ i hae
    rw [← this]; exact ha
  · -- an idle
    simp only [Circuit.idles, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at h
    obtain ⟨q, ⟨_, hnm, hnt⟩, hqe⟩ := h
    have hqi : q ∈ imgOf (N := concN C1) p := hin q (by rw [hop, ← hqe]; simp [Op.qubits])
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hqi
    refine ⟨[i0.val], mem_locsAt_idle _ _ _ i0.isLt ?_ ?_, key _ fun i hi => ?_⟩
    · -- not measured before
      rintro ⟨y, hy, hiy⟩
      obtain ⟨j', hj', hyj⟩ := tpl_take p.1 jf y hy
      apply hnm
      have hyo : (y.toOp (mapOf p) : Op (concN C1)) ∈ tickOps (conc C1) (16 * t + j') := by
        rw [tickOps_conc C1 t j' ht (by omega)]
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨y, hyj, rfl⟩⟩
      have hlen : 16 * t + jf ≤ (conc C1).ticks.length := by rw [conc_ticks_length]; omega
      have hfl := tick_sub (conc C1) (16 * t + j') (16 * t + jf) (by omega) hlen _ hyo
      unfold Circuit.measuredBefore
      refine List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hfl, ?_⟩, ?_⟩
      · cases y <;> simp [measIdx] at hiy <;> rfl
      · rw [qubits_toOp, List.mem_map]
        cases y <;> simp [measIdx] at hiy
        all_goals exact ⟨i0.val, by simp [OpN.idx, hiy], hi0⟩
    · -- not touched
      rintro ⟨y, hy, hiy⟩
      apply hnt
      unfold Circuit.touched
      rw [tickOps_conc C1 t jf ht hjf]
      refine List.mem_flatMap.mpr ⟨y.toOp (mapOf p), List.mem_flatMap.mpr ⟨p, hp,
        List.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
      rw [qubits_toOp, List.mem_map]
      exact ⟨i0.val, hiy, hi0⟩
    · rw [hop, ← hqe] at hi
      simp only [Op.qubits, List.mem_singleton] at hi
      rw [← hi0] at hi
      have := hinj i i0 hi
      simp [this]

end L2

end Q

end FTQC
