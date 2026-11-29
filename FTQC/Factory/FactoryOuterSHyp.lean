/-
Stage 11S, part 4: the `Hyp`/`TreeHypR` fields of the factory's inner decoding events
(`E_nodup`, `E_loc`, `E_locanc`, `E_ancdisj`), for every event of the tree (`oEvs t []`), from the
injectivity hypothesis `InjT`.

* `anc1_nodup`: the readings of an event are pairwise distinct (no dedup needed).
* `anc1_sector`: all readings of an event are in one sector; hence (`no_both_sectors`) no event
  consumes both sector-readings of one ancilla (stage 10B, finding 6).
* `hyp_fields`: the four fields.
-/
import Mathlib
import FTQC.Factory.FactoryOuterGood
import FTQC.Factory.FactoryOuterSLoc
import FTQC.Factory.FactoryOuterSCone

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-- attempt index of a reading (0 for a leaf reading) -/
def ORd.att : ORd → ℕ
  | .leaf _ _ => 0
  | .step _ a _ _ => a

/-- op index of a reading -/
def ORd.op : ORd → ℕ
  | .leaf _ k => k
  | .step _ _ k _ => k

/-! ## 1. Readings: no repetitions -/

theorem statR_nodup (kind2 : Bool) (t' : T2T) (q : TPos) (c : Fin 7) (s : Bool) :
    (statR kind2 t' q c s).Nodup := by
  cases t' with
  | leaf pi mu =>
    cases s
    · simp only [statR, (leaf_last kind2 c).1]
      simp [r2_ne]
    · simp only [statR, (leaf_last kind2 c).2]
      simp
  | node x np l r =>
    simp only [statR]
    refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
    · cases s
      · rw [(step_last x).1]; simp
      · rw [(step_last x).2]; simp
    · refine List.Pairwise.imp (fun {k k'} hne => ?_) (List.nodup_range)
      intro b hb hb'
      simp only [List.mem_map] at hb hb'
      obtain ⟨κ, -, rfl⟩ := hb
      obtain ⟨κ', -, h⟩ := hb'
      exact hne (congrArg (fun z => z.1.att) h).symm

lemma k2R_pos {kind2 : Bool} {l r : T2T} {p : TPos} {a : ℕ} {c : Fin 7} {q : ℕ × Bool}
    (hq : q.1 = 0 ∨ q.1 = 1) {b : ORd × Bool} (hb : b ∈ k2R kind2 l r p a c q) :
    b.1.pos = (decide (q.1 = 1), a) :: p := by
  unfold k2R at hb
  rcases hq with h | h
  · rw [if_pos h] at hb
    rw [(statR_mem hb).2.2.2, h]; rfl
  · rw [if_neg (by omega), if_pos h] at hb
    rw [(statR_mem hb).2.2.2, h]; rfl

lemma k2R_nodup (kind2 : Bool) (l r : T2T) (p : TPos) (a : ℕ) (c : Fin 7) (q : ℕ × Bool) :
    (k2R kind2 l r p a c q).Nodup := by
  unfold k2R
  split_ifs
  · exact statR_nodup _ _ _ _ _
  · exact statR_nodup _ _ _ _ _
  · exact List.nodup_nil

/-- **the readings of every event of the tree are pairwise distinct** -/
theorem eA_nodup {kind2 : Bool} {t : T2T} {e : OEv} (he : e ∈ oEvs t []) :
    (eA kind2 t e).Nodup := by
  rcases mem_oEvs he with ⟨p, pi, mu, k, hp, h1, h2, rfl⟩ | ⟨p, x, np, l, r, a, j, c, hp, ha, hj, rfl⟩
  · simp only [eA]
    refine (leaf_ev_struct' kind2 h1 h2).2.2.1.map fun q q' h => ?_
    have h2 := congrArg Prod.snd h
    exact Prod.ext (congrArg (fun z => z.1.op) h) h2
  · have hS := step_ev_struct' x hj
    rw [eA_node hp]
    refine List.Nodup.append ?_ ?_ ?_
    · refine hS.2.2.2.1.map fun q q' h => ?_
      have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg (fun z => z.1.op) h) h2
    · refine List.nodup_flatMap.mpr ⟨fun q _ => k2R_nodup _ _ _ _ _ _ _, ?_⟩
      refine List.Pairwise.imp_of_mem (fun {q q'} hq hq' hne => ?_) hS.2.2.2.2.1
      intro b hb hb'
      have e1 := k2R_pos (hS.2.2.1 q hq).1 hb
      have e2 := k2R_pos (hS.2.2.1 q' hq').1 hb'
      rw [e1] at e2
      have hd : decide (q.1 = 1) = decide (q'.1 = 1) := congrArg Prod.fst (List.cons.inj e2).1
      have h12 : q.1 = q'.1 := by
        rcases (hS.2.2.1 q hq).1 with h | h <;> rcases (hS.2.2.1 q' hq').1 with h' | h' <;>
          simp_all
      exact hne (Prod.ext h12 ((hS.2.2.1 q hq).2.trans (hS.2.2.1 q' hq').2.symm))
    · intro b hb hb'
      simp only [List.mem_map] at hb
      obtain ⟨q, -, rfl⟩ := hb
      obtain ⟨q', hq', hb'⟩ := List.mem_flatMap.mp hb'
      have := k2R_pos (hS.2.2.1 q' hq').1 hb'
      exact List.cons_ne_self _ _ this.symm

/-! ## 2. The four fields -/

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] {X : OCtx S} {t : T2T}

/-- **every event of the tree consumes readings of one sector only** -/
theorem anc1_sector {e : OEv} (he : e ∈ oEvs t []) : ∃ s, ∀ a ∈ X.anc1 t e, a.2 = s := by
  obtain ⟨-, s, hs⟩ := oEv_mem (kind2 := X.kind2) he
  exact ⟨s, fun a ha => (hs a (by rw [← X.anc1_eq]; exact ha)).2⟩

/-- **no event of the tree consumes both sector-readings of one ancilla** -/
theorem no_both_sectors {e : OEv} (he : e ∈ oEvs t []) (r : ORd) :
    ¬ ((r, false) ∈ X.anc1 t e ∧ (r, true) ∈ X.anc1 t e) := by
  rintro ⟨h1, h2⟩
  obtain ⟨s, hs⟩ := anc1_sector (X := X) he
  have := (hs _ h1).trans (hs _ h2).symm
  simp at this

theorem anc1_nodup {e : OEv} (he : e ∈ oEvs t []) : (X.anc1 t e).Nodup := by
  rw [X.anc1_eq]; exact eA_nodup he

/-- **The `E_*` fields of the factory's inner events**: for every event of the tree, its
readings are distinct (`E_nodup`), the locations of distinct coordinates are disjoint
(`E_loc`), locations avoid the sources of every consumed reading (`E_locanc`), and distinct
consumed readings have disjoint sources (`E_ancdisj`). -/
theorem hyp_fields (hinj : X.InjT t) {e : OEv} (he : e ∈ oEvs t []) :
    (X.anc1 t e).Nodup ∧
    (∀ i i', i ≠ i' → Disjoint (X.Loc1 t e i) (X.Loc1 t e i')) ∧
    (∀ a ∈ X.anc1 t e, ∀ i, Disjoint (X.Loc1 t e i) (R1f X.kA X.embA X.adv a)) ∧
    (∀ a ∈ X.anc1 t e, ∀ b ∈ X.anc1 t e, a ≠ b →
      Disjoint (R1f X.kA X.embA X.adv a) (R1f X.kA X.embA X.adv b)) := by
  obtain ⟨hL, s, hA⟩ := oEv_mem (kind2 := X.kind2) he
  have hA' : ∀ a ∈ X.anc1 t e, a.1 ∈ oRds t [] ∧ a.2 = s := fun a ha =>
    hA a (by rw [← X.anc1_eq]; exact ha)
  have cL : ∀ i, X.Cv t (fun x => ∃ o, x = .inl o ∧ o.coord = i) (X.Loc1 t e i) := by
    intro i
    rw [X.Loc1_eq]
    exact Cv_image fun o ho => ⟨(hL i o ho).1, o, rfl, (hL i o ho).2⟩
  have cR : ∀ a ∈ X.anc1 t e, X.Cv t (fun x => ∃ ℓ, x = .inr (a.1, ℓ))
      (R1f X.kA X.embA X.adv a) := fun a ha => Cv_R1f (hA' a ha).1 (fun ℓ => ⟨ℓ, rfl⟩) a.2
  refine ⟨anc1_nodup he, fun i i' hii => ?_, fun a ha i => ?_, fun a ha b hb hab => ?_⟩
  · refine disj_Cv hinj (cL i) (cL i') ?_
    rintro x ⟨o, rfl, h1⟩ ⟨o', h, h2⟩
    cases h
    exact hii (h1.symm.trans h2)
  · refine disj_Cv hinj (cL i) (cR a ha) ?_
    rintro x ⟨o, rfl, -⟩ ⟨ℓ, h⟩
    cases h
  · refine disj_Cv hinj (cR a ha) (cR b hb) ?_
    rintro x ⟨ℓ, rfl⟩ ⟨ℓ', h⟩
    have h1 : a.1 = b.1 := (Prod.mk.inj (Sum.inr.inj h)).1
    exact hab (Prod.ext h1 ((hA' a ha).2.trans (hA' b hb).2.symm))

end OCtx

end FactoryOuter

#print axioms FactoryOuter.eA_nodup
#print axioms FactoryOuter.OCtx.anc1_sector
#print axioms FactoryOuter.OCtx.no_both_sectors
#print axioms FactoryOuter.OCtx.hyp_fields

end FTQC
