/-
# Level 2: admissible pairs, and two faults are harmless

* `Adm t p a b`: the faults `a ≠ b` lie in the extended region `X` of `p` (its region and the
  error corrections of its input blocks) and not both in the error correction of one input block.
* `loc_main`: with no admissible pair of faults, the main part of the decoded insertion of a
  level-1 location is zero (the three cases of the gadget lemma).
* `overlap`: a pair of faults is admissible for at most one level-1 location, given `noBB` (no
  CX acts on the same pair of qubits as a CX one tick before).
* `two_good`: a fault set of at most two locations is never bad.
-/
import FTQC.Level2.Glue13

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

/-- two CXs on the same pair of qubits -/
def bbPair : Op n1 → Op n1 → Bool
  | .cx a b, .cx c d => (a == c && b == d) || (a == d && b == c)
  | _, _ => false

/-- no CX acts on the same pair of qubits as a CX of the tick before -/
def noBB (C1 : Circuit n1) : Bool :=
  (List.range C1.ticks.length).all fun t =>
    (tickOps C1 t).all fun o => (tickOps C1 (t + 1)).all fun o' => !bbPair o o'

lemma two_parts (o : Op n1) (pa pb : ℕ × ℕ) (ha : pa ∈ ecPartsOf o) (hb : pb ∈ ecPartsOf o)
    (hne : blkQ o pa.1 ≠ blkQ o pb.1) :
    ∃ c t, o = .cx c t ∧ ((blkQ o pa.1 = c.val ∧ blkQ o pb.1 = t.val) ∨
      (blkQ o pa.1 = t.val ∧ blkQ o pb.1 = c.val)) := by
  cases o <;> simp only [ecPartsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at ha hb
  · subst ha; subst hb; exact absurd rfl hne
  · subst ha; subst hb; exact absurd rfl hne
  · rename_i c t
    refine ⟨c, t, rfl, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [blkQ]
  · subst ha; subst hb; exact absurd rfl hne
  all_goals exact absurd ha (by simp)

lemma two_inb (o : Op n1) (oa ob : ℕ) (ha : oa ∈ (ltypeOf o).inb) (hb : ob ∈ (ltypeOf o).inb)
    (hne : oa ≠ ob) :
    ∃ c t, o = .cx c t ∧ ((blkQ o oa = c.val ∧ blkQ o ob = t.val) ∨
      (blkQ o oa = t.val ∧ blkQ o ob = c.val)) := by
  cases o <;> simp only [ltypeOf, LT_pz, LT_px, LT_cx, LT_id, LT_mz, LT_mx, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false] at ha hb
  · rename_i c t
    refine ⟨c, t, rfl, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [blkQ]
  all_goals first | (subst ha; subst hb; exact absurd rfl hne) | exact absurd ha (by simp)

lemma blkQ_inj (o : Op n1) (hcx : ∀ c t, o = .cx c t → c ≠ t) (oa ob : ℕ)
    (ha : oa ∈ (ltypeOf o).inb) (hb : ob ∈ (ltypeOf o).inb) (he : blkQ o oa = blkQ o ob) :
    oa = ob := by
  by_contra hne
  obtain ⟨c, t, rfl, h⟩ := two_inb o oa ob ha hb hne
  have := hcx c t rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact this (Fin.ext (by omega))

variable [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- `ℓ` lies in the extended region of `p` -/
def inX (t : ℕ) (p : Op n1 × ℕ) (ℓ : ℕ) : Prop :=
  inRec C1 t p ℓ ∨ ∃ ob ∈ (ltypeOf p.1).inb, inECq C1 t (blkQ p.1 ob) ℓ

/-- an admissible pair of faults of `p` -/
def Adm (t : ℕ) (p : Op n1 × ℕ) (a b : ℕ) : Prop :=
  a ≠ b ∧ inX C1 t p a ∧ inX C1 t p b ∧
    ¬ ∃ ob ∈ (ltypeOf p.1).inb, inECq C1 t (blkQ p.1 ob) a ∧ inECq C1 t (blkQ p.1 ob) b

lemma adm_symm (t : ℕ) (p : Op n1 × ℕ) (a b : ℕ) (h : Adm C1 t p a b) : Adm C1 t p b a :=
  ⟨fun e => h.1 e.symm, h.2.2.1, h.2.1, fun ⟨ob, hob, h1, h2⟩ => h.2.2.2 ⟨ob, hob, h2, h1⟩⟩

/-- an error-correction window lies in the region of a feeder -/
lemma ecq_rec (t q ℓ : ℕ) (h : inECq C1 t q ℓ) :
    ∃ t', t = t' + 1 ∧ ∃ ht' : t' < C1.ticks.length,
      ∃ p' ∈ (MLs C1)[t']'(by rw [MLs_length]; exact ht'),
        ∃ part ∈ ecPartsOf p'.1, blkQ p'.1 part.1 = q ∧ inRec C1 t' p' ℓ := by
  obtain ⟨t', e, ht', p', hp', part, hpart, hq, hin⟩ := h
  exact ⟨t', e, ht', p', hp', part, hpart, hq, ec_rec C1 t' p' part.1 part.2 hpart ℓ hin⟩

lemma rec_not_ec (F : L2Facts C1) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (q ℓ : ℕ) (h1 : inRec C1 t p ℓ)
    (h2 : inECq C1 t q ℓ) : False := by
  obtain ⟨t', rfl, ht', p', hp', _, _, _, hr⟩ := ecq_rec C1 t q ℓ h2
  have := (rec_mem C1 F _ _ ht ht' p p' hp hp' ℓ h1 hr).1
  omega

lemma ecq_disj (F : L2Facts C1) (t q1 q2 ℓ : ℕ) (h1 : inECq C1 t q1 ℓ) (h2 : inECq C1 t q2 ℓ) :
    q1 = q2 := by
  obtain ⟨t1, e1, ht1, p1, hp1, a, ha, hq1, hin1⟩ := h1
  obtain ⟨t2, e2, ht2, p2, hp2, b, hb, hq2, hin2⟩ := h2
  have : t1 = t2 := by omega
  subst this
  obtain ⟨rfl, rfl⟩ := ec_unique C1 F t1 ht1 p1 p2 hp1 hp2 a b ha hb ℓ hin1 hin2
  rw [← hq1, ← hq2]

/-- **The location theorem.** -/
theorem loc_adm (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (hps : p.1 ∈ seg C1 t)
    (hcx : ∀ c d, p.1 = .cx c d → c ≠ d)
    (hA : ∀ a ∈ Fs, ∀ b ∈ Fs, ¬ Adm C1 t p a.val b.val) :
    mainM (ltypeOf p.1) (mdelta (ltypeOf p.1) (uM C1 σ t p) (insM C1 σ t p)) = (0, 0) := by
  classical
  by_cases hrec : ∃ f ∈ Fs, inRec C1 t p f.val
  · obtain ⟨f, hf, hfr⟩ := hrec
    refine loc_one C1 F Fs σ hσ hσs t ht p hp f (fun ℓ hℓ hlr => ?_) (fun ob hob => ?_)
    · by_contra hne
      exact hA ℓ hℓ f hf ⟨fun e => hne (Fin.ext e), Or.inl hlr, Or.inl hfr,
        fun ⟨ob, _, h1, _⟩ => rec_not_ec C1 F t ht p hp _ _ hlr h1⟩
    · refine clean_in C1 F F.hV1 Fs σ hσ hσs t ht p.1 hps ob hob fun ℓ hℓ hE => ?_
      have hne : f.val ≠ ℓ.val := fun e => rec_not_ec C1 F t ht p hp _ _ hfr (e ▸ hE)
      exact hA f hf ℓ hℓ ⟨hne, Or.inl hfr, Or.inr ⟨ob, hob, hE⟩,
        fun ⟨ob', _, h1, _⟩ => rec_not_ec C1 F t ht p hp _ _ hfr h1⟩
  · push_neg at hrec
    by_cases hex : ∃ ob ∈ (ltypeOf p.1).inb, ∃ ℓ ∈ Fs, inECq C1 t (blkQ p.1 ob) ℓ.val
    · obtain ⟨ob0, hob0, ℓ0, hℓ0, hE0⟩ := hex
      refine loc_res C1 F Fs σ hσ hσs t ht p hp (fun ℓ hℓ h => hrec ℓ hℓ h) ob0
        (fun ob hob hne => clean_in C1 F F.hV1 Fs σ hσ hσs t ht p.1 hps ob hob fun ℓ hℓ hE => ?_)
      have hq : ∀ x, inECq C1 t (blkQ p.1 ob0) x → inECq C1 t (blkQ p.1 ob) x → False :=
        fun x h1 h2 => hne (blkQ_inj p.1 hcx ob ob0 hob hob0 (ecq_disj C1 F t _ _ x h2 h1))
      refine hA ℓ0 hℓ0 ℓ hℓ ⟨fun e => hq _ hE0 (e ▸ hE), Or.inr ⟨ob0, hob0, hE0⟩,
        Or.inr ⟨ob, hob, hE⟩, fun ⟨ob', hob', h1, h2⟩ => ?_⟩
      have e1 := ecq_disj C1 F t _ _ _ h1 hE0
      have e2 := ecq_disj C1 F t _ _ _ h2 hE
      exact hne (blkQ_inj p.1 hcx ob ob0 hob hob0 (e2.symm.trans e1))
    · push_neg at hex
      exact loc_res C1 F Fs σ hσ hσs t ht p hp (fun ℓ hℓ h => hrec ℓ hℓ h) 100
        (fun ob hob _ => clean_in C1 F F.hV1 Fs σ hσ hσs t ht p.1 hps ob hob
          fun ℓ hℓ hE => hex ob hob ℓ hℓ hE)

/-- the located location of a level-1 location -/
lemma loc_of (k : ℕ) (hk : k < C1.locs.length) :
    ∃ t, ∃ ht : t < C1.ticks.length, ∃ i, ∃ hi : i < (seg C1 t).length,
      k = segOff C1 t + i ∧ C1.locs.get ⟨k, hk⟩ = (seg C1 t)[i] ∧
      ∃ hi' : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length,
        (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 = (seg C1 t)[i] := by
  obtain ⟨t, ht, i, hi, hk', hg⟩ := loc_decomp C1 k hk
  exact ⟨t, ht, i, hi, hk', hg, by rw [mls_len C1 t ht]; exact hi, mls_get C1 t ht i hi⟩

/-- **No admissible pair: the main part of the decoded insertion is zero.** -/
theorem loc_main (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (i : ℕ)
    (hi : i < (seg C1 t).length)
    (hi' : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length)
    (hpi : (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 = (seg C1 t)[i])
    (hk : segOff C1 t + i < C1.locs.length)
    (hA : ∀ a ∈ Fs, ∀ b ∈ Fs,
      ¬ Adm C1 t (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]) a.val b.val) :
    mainPart (C1.locs.get ⟨segOff C1 t + i, hk⟩) (deltaS C1 σ (segOff C1 t + i)) = 0 := by
  set p := ((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i] with hpdef
  have hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht) := List.getElem_mem _
  obtain ⟨hk2, hget⟩ := loc_index C1 t i ht hi
  have hgk : C1.locs.get ⟨segOff C1 t + i, hk⟩ = p.1 := by rw [hpi, ← hget]
  have hcx : ∀ c d, p.1 = .cx c d → c ≠ d := fun c d h =>
    F.hC1 _ (by rw [← hgk]; exact List.get_mem _ _) c d h
  have hps : p.1 ∈ seg C1 t := by rw [hpi]; exact List.getElem_mem _
  have hm := loc_adm C1 F Fs σ hσ hσs t ht p hp hps hcx hA
  have hd := delta_local C1 F σ hσs t ht i hi p hp hpi
  rw [hgk]
  apply mainPart_zero
  · have := deltaOf_supp C1 (cutK n1 (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ)))
      (segOff C1 t + i) hk
    rw [hgk] at this
    exact this
  · unfold deltaS; rw [hd]; exact hm

end L2

end Q

end FTQC
