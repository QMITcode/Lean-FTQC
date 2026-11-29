/-
# Level 2: the location theorem

For the level-1 location `k = segOff t + i` (located as `p` in macro step `t`), the main part of
its decoded insertion is zero in the two cases of the gadget lemma:

* `loc_one`: at most one fault in `Rec(p)`, and every input block has zero syndromes at the start
  of the macro step;
* `loc_res`: no fault in `Rec(p)`, and all input blocks but (at most) one have zero syndromes.
-/
import FTQC.Level2.Glue10

namespace FTQC

namespace Q

namespace L2

open Finset

lemma mK_congr (L : LType) (ins ins' : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) (t : ℕ)
    (h : ∀ j < t, ins j = ins' j) : mK L ins v0 t = mK L ins' v0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mK]
    rw [ih fun j hj => h j (by omega), h t (by omega)]

lemma mdelta_congr (L : LType) (u : ℕ × ℕ) (ins ins' : ℕ → ℕ × ℕ)
    (h : ∀ j < 16, ins j = ins' j) : mdelta L u ins = mdelta L u ins' := by
  unfold mdelta; rw [mK_congr L ins ins' u 16 h]

lemma patMask_zero {N m : ℕ} [NeZero N] (mp : List ℕ) :
    patMask (pullP (N := N) mp m 0) = (0, 0) := by
  have hz : patBits (fun _ : Fin m => (0 : ZMod 2)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < m
    · rw [patBits_bit _ _ hi]; simp
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (patBits_lt' _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  simp only [patMask, pullP]
  exact Prod.ext hz hz

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- **No fault in the region; residual on at most one input block.** -/
theorem loc_res (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht))
    (hR : ∀ ℓ ∈ Fs, ¬ inRec C1 t p ℓ.val) (ob0 : ℕ)
    (hcl : ∀ ob ∈ (ltypeOf p.1).inb, ob ≠ ob0 →
      blkS (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)) (blkQ p.1 ob)) :
    mainM (ltypeOf p.1) (mdelta (ltypeOf p.1) (uM C1 σ t p) (insM C1 σ t p)) = (0, 0) := by
  obtain ⟨c, r, hc, hr, hu, _⟩ := u_split C1 F σ hσs t ht p hp ob0 hcl
  rw [mdelta_congr _ _ _ (fun _ => (0, 0)) fun j hj => by
    simp only [insM]; rw [pulled_zero C1 F Fs σ hσ t ht p hp hR j hj, patMask_zero], hu]
  exact loc_none _ (typeOK p.1) c hc r hr

/-- **At most one fault in the region; clean input blocks.** -/
theorem loc_one (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (f : Loc (conc C1))
    (hR : ∀ ℓ ∈ Fs, inRec C1 t p ℓ.val → ℓ = f)
    (hcl : ∀ ob ∈ (ltypeOf p.1).inb,
      blkS (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)) (blkQ p.1 ob)) :
    mainM (ltypeOf p.1) (mdelta (ltypeOf p.1) (uM C1 σ t p) (insM C1 σ t p)) = (0, 0) := by
  by_cases hf : f ∈ Fs ∧ inRec C1 t p f.val
  · obtain ⟨_, jf, hjf, rf, hrf, hfv, hin⟩ := hf
    obtain ⟨c, r, hc, _, hu, hr0⟩ := u_split C1 F σ hσs t ht p hp 100 (fun ob hob _ => hcl ob hob)
    rw [hr0 hcl] at hu
    set P := patMask (pullP (mapOf p) (ltypeOf p.1).m (σ f.val)) with hP
    have hins : ∀ j < 16, insM C1 σ t p j = if j = jf then P else (0, 0) := by
      intro j hj
      simp only [insM]
      rw [pulled_single C1 F Fs σ hσ t ht p hp f hR jf rf hjf hrf hfv j hj]
      split_ifs
      · rfl
      · exact patMask_zero _
    rw [mdelta_congr _ _ _ _ hins, hu, show pxor c (0, 0) = c by simp [pxor]]
    by_cases hP0 : P = (0, 0)
    · rw [show (fun j => if j = jf then P else ((0 : ℕ), (0 : ℕ))) = fun _ => (0, 0) by
        funext j; split_ifs <;> simp [hP0]]
      have := loc_none _ (typeOK p.1) c hc (0, 0) (Or.inl rfl)
      rwa [show pxor c (0, 0) = c by simp [pxor]] at this
    · obtain ⟨qs, hqs, hb⟩ := pulled_loc C1 F σ hσs t ht p hp jf hjf rf hrf hin
      rw [← hfv] at hb
      refine loc_single _ (typeOK p.1) c hc jf hjf qs hqs P ?_
      exact mem_paulisOn qs P.1 P.2 (fun b h => (hb b).1 h) (fun b h => (hb b).2 h) hP0
  · exact loc_res C1 F Fs σ hσ hσs t ht p hp (fun ℓ hℓ hin => hf ⟨hR ℓ hℓ hin ▸ hℓ,
      hR ℓ hℓ hin ▸ hin⟩) 100 (fun ob hob _ => hcl ob hob)

lemma zmod2_ne_one (a : ZMod 2) (h : a ≠ 1) : a = 0 := by
  revert a h; decide

lemma bitsOf_zero_supp (qs : List (Fin n1)) (x : Pat n1) (h : bitsOf qs x = 0)
    (hs : x ∈ supported qs.toFinset) : x = 0 := by
  funext q
  by_cases hq : q ∈ qs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hb := bitsOf_bit qs x i hi
    rw [h, Nat.zero_testBit] at hb
    exact zmod2_ne_one _ fun h1 => by simp [h1] at hb
  · simp only [supported, mem_filter, mem_univ, true_and] at hs
    exact hs q fun h => hq (List.mem_toFinset.mp h)

/-- the main part of a supported insertion vanishes when its local main part does -/
lemma mainPart_zero (o : Op n1) (v : Pat n1 × Pat n1) (hv : SuppIn o.qubits.toFinset v)
    (h : mainM (ltypeOf o) (bits2 o v) = (0, 0)) : mainPart o v = 0 := by
  have h1 := fun h' => bitsOf_zero_supp o.qubits v.1 h' hv.1
  have h2 := fun h' => bitsOf_zero_supp o.qubits v.2 h' hv.2
  cases o <;> simp only [ltypeOf, mainM, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx, bits2,
    Prod.mk.injEq] at h <;> simp only [mainPart] <;>
    first
    | (rw [h1 h.1]; rfl)
    | (rw [h2 h.2]; rfl)
    | (exact Prod.ext (h1 h.1) (h2 h.2))

end L2

end Q

end FTQC
