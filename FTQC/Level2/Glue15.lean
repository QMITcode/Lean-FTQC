/-
# Level 2: the overlap argument, and two faults are harmless

* `overlap`: a pair of faults is admissible for at most one level-1 location (given `noBB`).
* `two_good`: a fault set of at most two locations is never in `Bad2`.
-/
import FTQC.Level2.Glue14

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma rec_ecq (F : L2Facts C1) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (t2 q ℓ : ℕ) (h1 : inRec C1 t p ℓ)
    (h2 : inECq C1 t2 q ℓ) : t2 = t + 1 ∧ ∃ part ∈ ecPartsOf p.1, blkQ p.1 part.1 = q := by
  obtain ⟨t', rfl, ht', p', hp', part, hpart, hq, hr⟩ := ecq_rec C1 t2 q ℓ h2
  obtain ⟨rfl, rfl⟩ := rec_mem C1 F _ _ ht ht' p p' hp hp' ℓ h1 hr
  exact ⟨rfl, part, hpart, hq⟩

lemma ecq_time (F : L2Facts C1) (t t2 q q2 ℓ : ℕ) (h1 : inECq C1 t q ℓ) (h2 : inECq C1 t2 q2 ℓ) :
    t = t2 := by
  obtain ⟨t', rfl, ht', p', hp', _, _, _, hr⟩ := ecq_rec C1 t q ℓ h1
  obtain ⟨t2', rfl, ht2', p2', hp2', _, _, _, hr2⟩ := ecq_rec C1 t2 q2 ℓ h2
  have := (rec_mem C1 F _ _ ht' ht2' p' p2' hp' hp2' ℓ hr hr2).1
  omega

/-- two distinct locations of a tick share no input qubit -/
lemma shared_in (F : L2Facts C1) (t : ℕ) (ht : t < C1.ticks.length) (i i2 : ℕ)
    (hi : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length)
    (hi2 : i2 < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length) (hne : i ≠ i2) (ob ob2 : ℕ)
    (hob : ob ∈ (ltypeOf (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1).inb)
    (hob2 : ob2 ∈ (ltypeOf (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i2]).1).inb)
    (he : blkQ (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 ob =
      blkQ (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i2]).1 ob2) : False := by
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  have hG := F.hDJ _ (List.getElem_mem hkM)
  set G := (MLs C1)[t]'(by rw [MLs_length]; exact ht)
  have hm1 := inb_m G[i].1 ob hob
  have hm2 := inb_m G[i2].1 ob2 hob2
  have e1 := map_in G[i] ob hob 0 (by norm_num)
  have e2 := map_in G[i2] ob2 hob2 0 (by norm_num)
  rw [Nat.add_zero, he] at e1
  rw [Nat.add_zero] at e2
  have hQ1 : (gat (mapOf G[i]) ob : Fin (concN C1)) ∈ imgOf G[i] :=
    Finset.mem_image.mpr ⟨⟨ob, by omega⟩, mem_univ _, rfl⟩
  have hQ2 : (gat (mapOf G[i2]) ob2 : Fin (concN C1)) ∈ imgOf G[i2] :=
    Finset.mem_image.mpr ⟨⟨ob2, by omega⟩, mem_univ _, rfl⟩
  have heq : (gat (mapOf G[i]) ob : Fin (concN C1)) = gat (mapOf G[i2]) ob2 := by
    simp only [gat, e1, e2]
    rfl
  rw [heq] at hQ1
  exact img_disj_idx C1 G hG i2 i hi2 hi (Ne.symm hne) _ hQ2 hQ1

lemma cx_tick (t : ℕ) (o : Op n1) (ho : o ∈ seg C1 t) (c d : Fin n1) (hcx : o = .cx c d) :
    o ∈ tickOps C1 t := by
  rcases List.mem_append.mp ho with h | h
  · exact h
  · simp only [Circuit.idles, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    cases hcx

/-- the ordered case: a fault of the region of `p` in an input EC of `p2` -/
lemma ov_aux (F : L2Facts C1) (hBB : noBB C1 = true) (t t2 : ℕ) (ht : t < C1.ticks.length)
    (ht2 : t2 < C1.ticks.length) (p p2 : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht))
    (hp2 : p2 ∈ (MLs C1)[t2]'(by rw [MLs_length]; exact ht2))
    (hps : p.1 ∈ seg C1 t) (hps2 : p2.1 ∈ seg C1 t2)
    (hcx2 : ∀ c d, p2.1 = .cx c d → c ≠ d) (a b : ℕ)
    (A1 : Adm C1 t p a b) (A2 : Adm C1 t2 p2 a b) (hRa : inRec C1 t p a)
    (oba : ℕ) (hoba : oba ∈ (ltypeOf p2.1).inb) (hEa : inECq C1 t2 (blkQ p2.1 oba) a) : False := by
  obtain ⟨rfl, pa, hpa, hqa⟩ := rec_ecq C1 F t ht p hp t2 _ a hRa hEa
  -- the second fault is also in the region of `p` and an input EC of `p2`
  have hb : inRec C1 t p b ∧ ∃ obb ∈ (ltypeOf p2.1).inb, inECq C1 (t + 1) (blkQ p2.1 obb) b := by
    rcases A1.2.2.1 with hRb | ⟨ob1, _, hEb⟩
    · rcases A2.2.2.1 with hRb2 | hEb2
      · have := (rec_mem C1 F _ _ ht ht2 p p2 hp hp2 b hRb hRb2).1; omega
      · exact ⟨hRb, hEb2⟩
    · rcases A2.2.2.1 with hRb2 | ⟨ob2, _, hEb2⟩
      · have := (rec_ecq C1 F (t + 1) ht2 p2 hp2 t _ b hRb2 hEb).1; omega
      · have := ecq_time C1 F _ _ _ _ b hEb hEb2; omega
  obtain ⟨hRb, obb, hobb, hEb⟩ := hb
  obtain ⟨_, pb, hpb, hqb⟩ := rec_ecq C1 F t ht p hp (t + 1) _ b hRb hEb
  have hab : oba ≠ obb := by
    rintro rfl
    exact A2.2.2.2 ⟨oba, hoba, hEa, hEb⟩
  have hq2 : blkQ p2.1 oba ≠ blkQ p2.1 obb := fun e => hab (blkQ_inj p2.1 hcx2 _ _ hoba hobb e)
  obtain ⟨c, d, hcd, hc⟩ := two_parts p.1 pa pb hpa hpb (by rw [hqa, hqb]; exact hq2)
  obtain ⟨c', d', hcd', hc'⟩ := two_inb p2.1 oba obb hoba hobb hab
  have hbb : bbPair p.1 p2.1 = true := by
    rw [hcd, hcd']
    rw [hqa, hqb] at hc
    simp only [bbPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hchk := List.all_eq_true.mp hBB t (List.mem_range.mpr ht)
  have h1 := List.all_eq_true.mp hchk p.1 (cx_tick C1 t p.1 hps c d hcd)
  have h2 := List.all_eq_true.mp h1 p2.1 (cx_tick C1 (t + 1) p2.1 hps2 c' d' hcd')
  rw [hbb] at h2
  exact absurd h2 (by decide)

/-- **A pair of faults is admissible for at most one location.** -/
theorem overlap (F : L2Facts C1) (hBB : noBB C1 = true) (t t2 : ℕ) (ht : t < C1.ticks.length)
    (ht2 : t2 < C1.ticks.length) (i i2 : ℕ)
    (hi : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length)
    (hi2 : i2 < ((MLs C1)[t2]'(by rw [MLs_length]; exact ht2)).length)
    (hps : (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 ∈ seg C1 t)
    (hps2 : (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]).1 ∈ seg C1 t2)
    (hcx : ∀ c d, (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 = .cx c d → c ≠ d)
    (hcx2 : ∀ c d, (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]).1 = .cx c d → c ≠ d)
    (hne : ¬ (t = t2 ∧ i = i2)) (a b : ℕ)
    (A1 : Adm C1 t (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]) a b)
    (A2 : Adm C1 t2 (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]) a b) : False := by
  have hp := List.getElem_mem hi
  have hp2 := List.getElem_mem hi2
  rcases A1.2.1 with hRa | ⟨ob, hob, hEa⟩ <;> rcases A2.2.1 with hRa2 | ⟨ob2, hob2, hEa2⟩
  · -- both regions
    obtain ⟨rfl, rfl⟩ := rec_idx C1 F t t2 ht ht2 i i2 hi hi2 a hRa hRa2
    exact hne ⟨rfl, rfl⟩
  · exact ov_aux C1 F hBB t t2 ht ht2 _ _ hp hp2 hps hps2 hcx2 a b A1 A2 hRa ob2 hob2 hEa2
  · exact ov_aux C1 F hBB t2 t ht2 ht _ _ hp2 hp hps2 hps hcx a b A2 A1 hRa2 ob hob hEa
  · -- both input ECs: the same qubit enters two locations of one tick
    have htt := ecq_time C1 F _ _ _ _ a hEa hEa2
    subst htt
    have hq := ecq_disj C1 F t _ _ a hEa hEa2
    exact shared_in C1 F t ht i i2 hi hi2 (fun e => hne ⟨rfl, e⟩) ob ob2 hob hob2 hq

end L2

end Q

end FTQC
