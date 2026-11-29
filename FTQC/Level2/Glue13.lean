/-
# Level 2: feeders, and clean input blocks

* `feeder`: every input block of a level-1 location at tick `t` is the output block of an EC part
  of the location acting on that qubit at tick `t − 1`.
* `inECq t q`: the windows of the EC parts of macro step `t − 1` whose output block is qubit `q`.
* `clean_in`: with no fault there, the data block of `q` has zero syndromes at the start of macro
  step `t` (`resid_zero`).
-/
import FTQC.Level2.Glue12

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

lemma blkQ_mem (o : Op n1) (ob : ℕ) (hob : ob ∈ (ltypeOf o).inb) :
    ∃ q ∈ o.qubits, q.val = blkQ o ob := by
  cases o <;> simp only [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at hob
  · rename_i c t
    rcases hob with rfl | rfl
    · exact ⟨c, by simp [Op.qubits], by simp [blkQ]⟩
    · exact ⟨t, by simp [Op.qubits], by simp [blkQ]⟩
  all_goals exact ⟨_, by simp [Op.qubits], rfl⟩

lemma inb_notprep (o : Op n1) (ob : ℕ) (hob : ob ∈ (ltypeOf o).inb) : o.isPrep = false := by
  cases o <;> simp_all [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx, Op.isPrep]

lemma out_part (o : Op n1) (hm : o.isMeas = false) (q : Fin n1) (hq : q ∈ o.qubits) :
    ∃ part ∈ ecPartsOf o, blkQ o part.1 = q.val := by
  cases o <;> simp only [Op.qubits, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hq
  · subst hq; exact ⟨(0, 11), by simp [ecPartsOf], rfl⟩
  · subst hq; exact ⟨(0, 11), by simp [ecPartsOf], rfl⟩
  · rcases hq with rfl | rfl
    · exact ⟨(0, 14), by simp [ecPartsOf], rfl⟩
    · exact ⟨(7, 36), by simp [ecPartsOf], rfl⟩
  · subst hq; exact ⟨(0, 7), by simp [ecPartsOf], rfl⟩
  all_goals simp [Op.isMeas] at hm

lemma compMap_getD (mp1 mp2 : List ℕ) (i : ℕ) (hi : i < mp2.length) :
    (compMap mp1 mp2).getD i 0 = mp1.getD (mp2.getD i 0) 0 := by
  simp [compMap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

/-- the output block of an EC part is a data block -/
lemma map_out (p : Op n1 × ℕ) (off s : ℕ) (hpart : (off, s) ∈ ecPartsOf p.1) :
    ∀ i < 7, (compMap (mapOf p) (mapB off s)).getD i 0 = (dataMap (blkQ p.1 off)).getD i 0 := by
  intro i hi
  rw [compMap_getD _ _ i (by simp [mapB]; omega)]
  have hb : (mapB off s).getD i 0 = off + i := by
    simp only [mapB, gd_app, gd_mr, List.length_map, List.length_range, if_pos hi]
  rw [hb]
  obtain ⟨o, e⟩ := p
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hpart
  · obtain ⟨rfl, rfl⟩ := hpart
    simp only [mapOf, locMap, prepMap, ecMap, blkQ, dataMap, slotMap, gd_app, gd_mr,
      List.length_append, List.length_map, List.length_range] <;> split_ifs <;>
      first | omega | simp_all
  · obtain ⟨rfl, rfl⟩ := hpart
    simp only [mapOf, locMap, prepMap, ecMap, blkQ, dataMap, slotMap, gd_app, gd_mr,
      List.length_append, List.length_map, List.length_range] <;> split_ifs <;>
      first | omega | simp_all
  · rcases hpart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapOf, locMap, prepMap, ecMap, blkQ, dataMap, slotMap, gd_app, gd_mr,
      List.length_append, List.length_map, List.length_range] <;> split_ifs <;>
      first | omega | simp_all
  · obtain ⟨rfl, rfl⟩ := hpart
    simp only [mapOf, locMap, prepMap, ecMap, blkQ, dataMap, slotMap, gd_app, gd_mr,
      List.length_append, List.length_map, List.length_range] <;> split_ifs <;>
      first | omega | simp_all

variable [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma mem_seg_tick (t : ℕ) (ht : t < C1.ticks.length) (o : Op n1) (ho : o ∈ C1.ticks[t]) :
    o ∈ seg C1 t := by
  refine List.mem_append_left _ ?_
  simp only [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  exact ho

lemma located (t : ℕ) (ht : t < C1.ticks.length) (o : Op n1) (ho : o ∈ seg C1 t) :
    ∃ p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht), p.1 = o := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  exact ⟨_, List.getElem_mem (by rw [mls_len C1 t ht]; exact hi), mls_get C1 t ht i hi⟩

/-- **Every input block has a feeder.** -/
theorem feeder (hV1 : C1.Valid) (t : ℕ) (ht : t < C1.ticks.length) (o : Op n1) (ho : o ∈ seg C1 t)
    (ob : ℕ) (hob : ob ∈ (ltypeOf o).inb) :
    ∃ t', t = t' + 1 ∧ ∃ ht' : t' < C1.ticks.length,
      ∃ p' ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht'),
        ∃ part ∈ ecPartsOf p'.1, blkQ p'.1 part.1 = blkQ o ob := by
  obtain ⟨q, hq, hqv⟩ := blkQ_mem o ob hob
  rw [← hqv]
  have hlive : q ∈ C1.preppedBefore t ∧ q ∉ C1.measuredBefore t := by
    rcases List.mem_append.mp ho with h | h
    · simp only [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        Option.getD_some] at h
      have hz : (C1.ticks[t], t) ∈ C1.ticks.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [ht]
      have hV4 := hV1.2.2.2 _ hz o h q hq
      exact ⟨hV4.1 (inb_notprep o ob hob), hV4.2⟩
    · simp only [Circuit.idles, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at h
      obtain ⟨q', ⟨hp, hm, _⟩, rfl⟩ := h
      simp only [Op.qubits, List.mem_singleton] at hq
      subst hq
      exact ⟨hp, hm⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
    rcases t with _ | t'
    · simp [Circuit.preppedBefore] at hlive
    · exact ⟨t', rfl⟩
  have ht' : t' < C1.ticks.length := by omega
  rw [preppedBefore_succ C1 t' ht', measuredBefore_succ C1 t' ht'] at hlive
  simp only [List.mem_append, not_or] at hlive
  obtain ⟨hpb, hnm, hnm'⟩ := hlive
  refine ⟨t', rfl, ht', ?_⟩
  by_cases htouch : ∃ o' ∈ C1.ticks[t'], q ∈ o'.qubits
  · obtain ⟨o', ho', hqo'⟩ := htouch
    have hm : o'.isMeas = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact hnm' (List.mem_flatMap.mpr ⟨o', List.mem_filter.mpr ⟨ho', hc⟩, hqo'⟩)
    obtain ⟨p', hp', rfl⟩ := located C1 t' ht' o' (mem_seg_tick C1 t' ht' o' ho')
    obtain ⟨part, hpart, he⟩ := out_part p'.1 hm q hqo'
    exact ⟨p', hp', part, hpart, he⟩
  · have hpb' : q ∈ C1.preppedBefore t' := by
      rcases hpb with h | h
      · exact h
      · obtain ⟨o', ho', hqo'⟩ := List.mem_flatMap.mp h
        exact absurd ⟨o', (List.mem_filter.mp ho').1, hqo'⟩ htouch
    have hidle : Op.idle q ∈ seg C1 t' := by
      refine List.mem_append_right _ ?_
      simp only [Circuit.idles, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      refine ⟨q, ⟨hpb', hnm, fun hT => htouch ?_⟩, rfl⟩
      unfold Circuit.touched at hT
      simp only [tickOps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht',
        Option.getD_some] at hT
      obtain ⟨o', ho', hqo'⟩ := List.mem_flatMap.mp hT
      exact ⟨o', ho', hqo'⟩
    obtain ⟨p', hp', hpe⟩ := located C1 t' ht' _ hidle
    refine ⟨p', hp', (0, 7), by rw [hpe]; simp [ecPartsOf], by rw [hpe]; rfl⟩

/-- `ℓ` lies in the error correction of qubit `q` before macro step `t` -/
def inECq (t q ℓ : ℕ) : Prop :=
  ∃ t', t = t' + 1 ∧ ∃ ht' : t' < C1.ticks.length,
    ∃ p' ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht'),
      ∃ part ∈ ecPartsOf p'.1, blkQ p'.1 part.1 = q ∧ inEC C1 t' p' part.1 part.2 ℓ

/-- **Clean input blocks.** -/
theorem clean_in (F : L2Facts C1) (hV1 : C1.Valid) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (o : Op n1)
    (ho : o ∈ seg C1 t) (ob : ℕ) (hob : ob ∈ (ltypeOf o).inb)
    (hF : ∀ ℓ ∈ Fs, ¬ inECq C1 t (blkQ o ob) ℓ.val) :
    blkS (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)) (blkQ o ob) := by
  obtain ⟨t', rfl, ht', p', hp', part, hpart, hq⟩ := feeder C1 hV1 t ht o ho ob hob
  have hr := resid_zero C1 F Fs σ hσ hσs t' ht' p' hp' part.1 part.2 hpart
    (fun ℓ hℓ hw => hF ℓ hℓ ⟨t', rfl, ht', p', hp', part, hpart, hq, Or.inl hw⟩)
    (fun ℓ hℓ hw => hF ℓ hℓ ⟨t', rfl, ht', p', hp', part, hpart, hq, Or.inr hw⟩)
  rw [show 16 * t' + 16 = 16 * (t' + 1) by omega] at hr
  have hSB : (0 : ℕ) + 7 ≤ SB.m := by decide
  have e := fun (x : Pat (concN C1)) => blk_pull (N := concN C1) (m := SB.m)
    (compMap (mapOf p') (mapB part.1 part.2)) (dataMap (blkQ o ob)) 0 hSB
    (fun i hi => by rw [Nat.zero_add, map_out p' part.1 part.2 hpart i hi, hq]) x
  simp only [pow_zero, Nat.div_one] at e
  unfold blkS
  simp only [pullP] at hr ⊢
  rw [e, e] at hr
  exact hr

end L2

end Q

end FTQC
