/-
# Level 2: a fault-free error correction leaves a codeword

For the located location `p'` of macro step `t'` and one of its EC parts `(off, s)`: if no fault
lies in the EC part (the slot over ticks `16 t' .. 16 t' + 12`, data block and slot over ticks
`16 t' + 13 .. 16 t' + 15`), the output block is a codeword at the end of the macro step
(`resid_zero`).
-/
import FTQC.Level2.Glue6
import FTQC.Level2.EcZeroThm

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- the slots of the EC parts are fresh in their templates -/
lemma slot_fresh (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    ∀ i < 22, (ltypeOf o).fresh.testBit (s + i) = true := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_pz.fresh.testBit (11 + i) = true)
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_px.fresh.testBit (11 + i) = true)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (by decide : ∀ i < 22, LT_cx.fresh.testBit (14 + i) = true)
    · exact (by decide : ∀ i < 22, LT_cx.fresh.testBit (36 + i) = true)
  · obtain ⟨rfl, rfl⟩ := h; exact (by decide : ∀ i < 22, LT_id.fresh.testBit (7 + i) = true)
  all_goals exact absurd h (by simp)

lemma ecParts_lt (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    s + 22 ≤ (ltypeOf o).m ∧ off + 7 ≤ (ltypeOf o).m := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := h; simp [ltypeOf, LT_pz]
  · obtain ⟨rfl, rfl⟩ := h; simp [ltypeOf, LT_px]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ltypeOf, LT_cx]
  · obtain ⟨rfl, rfl⟩ := h; simp [ltypeOf, LT_id]
  all_goals exact absurd h (by simp)

lemma compMap_len (mp1 mp2 : List ℕ) : (compMap mp1 mp2).length = mp2.length := by
  simp [compMap]

lemma mapA_len (s : ℕ) : (mapA s).length = SA.m := by simp [mapA]; rfl

lemma mapB_len (o s : ℕ) : (mapB o s).length = SB.m := by simp [mapB]; rfl

lemma mapA_lt (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    ∀ i < SA.m, (mapA s).getD i 0 < (ltypeOf o).m := by
  intro i hi
  have := (ecParts_lt o off s h).1
  have hSA : SA.m = 22 := rfl
  rw [mapA, gd_mr, if_pos (by omega)]; omega

lemma mapB_lt (o : Op n1) (off s : ℕ) (h : (off, s) ∈ ecPartsOf o) :
    ∀ i < SB.m, (mapB off s).getD i 0 < (ltypeOf o).m := by
  intro i hi
  have h1 := (ecParts_lt o off s h).1
  have h2 := (ecParts_lt o off s h).2
  have hSB : SB.m = 29 := rfl
  rw [mapB, gd_app, gd_mr, gd_mr]
  simp only [List.length_map, List.length_range]
  split_ifs <;> omega

/-- every location of a window of the feeder's macro step is inside or outside an EC sub-image -/
lemma win_inout (F : L2Facts C1) (t' : ℕ) (ht' : t' < C1.ticks.length) (p' : Op n1 × ℕ)
    (hp' : p' ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht')) (ms : List ℕ) (k : ℕ)
    (hl : k ≤ ms.length) (h2 : ∀ i < k, ms.getD i 0 < (ltypeOf p'.1).m) (j : ℕ) (hj : j < 16)
    (hloc : ∀ op ∈ tickOps (locCirc p'.1) j, op.Inside (img (N := (ltypeOf p'.1).m) ms k) ∨
      op.Outside (img (N := (ltypeOf p'.1).m) ms k)) :
    ∀ op ∈ seg (conc C1) (16 * t' + j), op.Inside (img (N := concN C1) (compMap (mapOf p') ms) k) ∨
      op.Outside (img (N := concN C1) (compMap (mapOf p') ms) k) := by
  have hkM : t' < (MLs C1).length := by rw [MLs_length]; exact ht'
  have hG := F.hDJ _ (List.getElem_mem hkM)
  have hinj := inj_of_DJ _ hG p' hp'
  have hsub : ∀ q ∈ img (N := concN C1) (compMap (mapOf p') ms) k, q ∈ imgOf p' := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    rw [← gat_comp (mapOf p') ms k hl h2 i.val i.isLt]
    exact Finset.mem_image.mpr ⟨_, mem_univ _, rfl⟩
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · rw [tickOps_conc C1 t' j ht' hj] at h
    obtain ⟨y, hy, hop'⟩ := List.mem_flatMap.mp h
    by_cases hyp : y = p'
    · subst hyp
      rw [tickOf_eq, List.mem_map] at hop'
      obtain ⟨x, hx, rfl⟩ := hop'
      rcases hloc x hx with hin | hout
      · exact Or.inl (place_inside _ _ k hl h2 x hin)
      · exact Or.inr (place_outside _ _ k hl h2 hinj x hout)
    · obtain ⟨A, B, hAB⟩ := List.append_of_mem hp'
      have hyAB : y ∈ A ++ B := by
        rw [hAB] at hy
        rcases List.mem_append.mp hy with h1 | h1
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1 hyp
          · exact List.mem_append_right _ h1
      exact Or.inr fun q hq hqS =>
        outside_other _ hG A B p' hAB y hyAB j op hop' q hq (hsub q hqS)
  · simp only [Circuit.idles, List.mem_map] at h
    obtain ⟨q, _, rfl⟩ := h
    by_cases hq : q ∈ img (N := concN C1) (compMap (mapOf p') ms) k
    · exact Or.inl fun r hr => by simp [Op.qubits] at hr; rw [hr]; exact hq
    · exact Or.inr fun r hr => by simp [Op.qubits] at hr; rw [hr]; exact hq

/-- **A fault-free error correction leaves a codeword.** -/
theorem resid_zero (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t' : ℕ) (ht' : t' < C1.ticks.length) (p' : Op n1 × ℕ)
    (hp' : p' ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht')) (off s : ℕ)
    (hpart : (off, s) ∈ ecPartsOf p'.1)
    (hFA : ∀ ℓ ∈ Fs, ¬ inWin (conc C1) (16 * t') 13
      (fun _ => img (N := concN C1) (compMap (mapOf p') (mapA s)) SA.m) ℓ.val)
    (hFB : ∀ ℓ ∈ Fs, ¬ inWin (conc C1) (16 * t' + 13) 3
      (fun _ => img (N := concN C1) (compMap (mapOf p') (mapB off s)) SB.m) ℓ.val) :
    syn (patBits (pullP (N := concN C1) (compMap (mapOf p') (mapB off s)) SB.m
      (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t' + 16))).1 % 128) = 0 ∧
    syn (patBits (pullP (N := concN C1) (compMap (mapOf p') (mapB off s)) SB.m
      (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t' + 16))).2 % 128) = 0 := by
  have hkM : t' < (MLs C1).length := by rw [MLs_length]; exact ht'
  have hG := F.hDJ _ (List.getElem_mem hkM)
  obtain ⟨_, _, hA1, _, _, hB1, _, _⟩ := ec_bridge_of p'.1 off s hpart
  have hlA : SA.m ≤ (mapA s).length := by rw [mapA_len]
  have hlB : SB.m ≤ (mapB off s).length := by rw [mapB_len]
  have h2A := mapA_lt p'.1 off s hpart
  have h2B := mapB_lt p'.1 off s hpart
  have hlen : 16 * t' + 16 ≤ (conc C1).ticks.length := by rw [conc_ticks_length]; omega
  rw [← pull_comp (mapOf p') (mapB off s) hlB h2B,
    loc_bridge C1 t' ht' hG p' hp' (insT (conc C1) σ) 16 le_rfl]
  apply ec_zero_local p'.1 off s hpart
  · -- the slot is fresh at the start of the macro step
    rw [pull_comp (mapOf p') (mapA s) hlA h2A]
    have hgA : ∀ i : Fin SA.m, (gat (compMap (mapOf p') (mapA s)) i.val : Fin (concN C1)) =
        gat (mapOf p') (s + i.val) := by
      intro i
      rw [← gat_comp (mapOf p') (mapA s) SA.m hlA h2A i.val i.isLt]
      congr 1
      have : SA.m = 22 := rfl
      simp only [gat, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (h2A i.val i.isLt)]
      simp [mapA, gd_mr, show i.val < 22 by omega]
    have hlt := (ecParts_lt p'.1 off s hpart).1
    have hfz := fun (i : Fin SA.m) => fresh_zero C1 F σ hσs t' ht' p' hp' (s + i.val)
      (by have : SA.m = 22 := rfl; omega) (slot_fresh p'.1 off s hpart i.val
        (by have : SA.m = 22 := rfl; omega))
    simp only [pullP]
    refine Prod.ext ?_ ?_ <;> funext i <;> simp only [hgA] <;> simp [(hfz i).1, (hfz i).2] <;> rfl
  · intro j hj
    rw [pull_comp (mapOf p') (mapA s) hlA h2A]
    exact pulled_zero_gen (conc C1) Fs σ hσ (16 * t') 13 (by omega) _ _ (fun _ _ => rfl)
      (fun j' hj' => win_inout C1 F t' ht' p' hp' (mapA s) SA.m hlA h2A j' (by omega)
        (by simpa using hA1 j' hj')) hFA j hj
  · intro j hj
    rw [pull_comp (mapOf p') (mapB off s) hlB h2B, show 16 * t' + (13 + j) = 16 * t' + 13 + j by omega]
    exact pulled_zero_gen (conc C1) Fs σ hσ (16 * t' + 13) 3 (by omega) _ _ (fun _ _ => rfl)
      (fun j' hj' => by
        rw [show 16 * t' + 13 + j' = 16 * t' + (13 + j') by omega]
        exact win_inout C1 F t' ht' p' hp' (mapB off s) SB.m hlB h2B (13 + j') (by omega)
          (hB1 j' hj')) hFB j hj

end L2

end Q

end FTQC
