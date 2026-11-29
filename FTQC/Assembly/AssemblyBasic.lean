/-
Stage 12, part 2: the basic facts of the run: injectivity of the three factories (`InjT`),
`OK2` of their trees, the factory's semantic events are the global bad events (`evO_eq`),
`M.Valid Q` (every field, from `valid_c1` and `root_valid`), `M.WF`, and the honest
consequence: outside `X.Final` the X-sector output of op 8 has logical error 0.
-/
import Mathlib
import FTQC.Assembly.AssemblyDefs

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

section Run

variable (adv : Finset S → S → V)

/-! ## 1. Injectivity and `OK2` of the factories -/

lemma mem_TLs_inr {k2 : Bool} {t : T2T} {r : ORd} {ℓ : Loc} (h : Sum.inr (r, ℓ) ∈ TLs k2 t) :
    r ∈ oRds t [] := by
  unfold TLs at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨o, -, ho⟩ := Finset.mem_image.mp h
    cases ho
  · obtain ⟨r', hr', h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ℓ', -, h''⟩ := Finset.mem_image.mp h'
    cases h''
    exact hr'

lemma ctx_emb (b : Fin 3) (x : SLoc) (hx : x ∈ TLs (kind2 b) (tree b)) :
    (ctx adv b).emb x = embG (.fac b x) := by
  rcases x with o | ⟨r, ℓ⟩
  · rfl
  · show (if r ∈ oRds (tree b) [] then embG (.fac b (.inr (r, ℓ))) else embG (.dum ℓ)) = _
    rw [if_pos (mem_TLs_inr hx)]

/-- **the one injectivity hypothesis of every factory holds** -/
theorem ctx_injT (b : Fin 3) : (ctx adv b).InjT (tree b) := by
  intro x hx y hy hxy
  rw [ctx_emb adv b x (Finset.mem_coe.mp hx), ctx_emb adv b y (Finset.mem_coe.mp hy)] at hxy
  have h := embG_injOn (fac_mem_Univ (Finset.mem_coe.mp hx)) (fac_mem_Univ (Finset.mem_coe.mp hy)) hxy
  cases h; rfl

lemma ctx_kind2 (b : Fin 3) : (ctx adv b).kind2 = kind2 b := rfl

theorem ok2 (b : Fin 3) : OK2 (kind2 b) (tree b) := by
  fin_cases b <;>
    simp [tree, kind2, zero2K, plus2K, np2K, Steane.leaf2, OK2, wminOf, tabK]

/-! ## 2. The factory's bad events are the global ones -/

lemma coneBad_map {S' C Q' Q'' : Type*} [DecidableEq S'] [Fintype S'] [DecidableEq C] [Fintype C]
    [DecidableEq Q'] [DecidableEq Q''] (J : Q'' → Finset (Finset S')) (D : Q'' → C → Finset (Finset S'))
    (L : C → Finset S') (l : List Q') (g : Q' → Q'') (t : ℕ) :
    Closure.coneBad J D L (l.map g) t = Closure.coneBad (fun a => J (g a)) (fun a => D (g a)) L l t := by
  have key : ∀ (P : Q'' → Prop), (∃ a ∈ l.map g, P a) ↔ ∃ a ∈ l, P (g a) := fun P => by simp
  simp only [Closure.coneBad, Closure.dirtSet, key]

/-- **on the events of its tree, the semantic event of factory `b` is the global bad event** -/
theorem evO_eq (b : Fin 3) {e : OEv} (he : e ∈ oEvs (tree b) []) :
    (ctx adv b).evO (tree b) e = evB adv b e := by
  unfold evB LocF ancF
  rw [if_pos he, if_pos he, coneBad_map]
  rfl

theorem evO_sub (b : Fin 3) : ∀ e ∈ oEvs (tree b) [], (ctx adv b).evO (tree b) e ⊆ evB adv b e :=
  fun e he => (evO_eq adv b he).le

/-! ## 3. `Valid` -/

/-- **the stage-9 contracts of all readings, for the run** -/
theorem valid : (M adv).Valid (Q adv) := by
  have hR := fun (q0 : ℕ × Bool) => OCtx.root_valid (X := ctx adv (tb q0.1)) (t := tree (tb q0.1))
    (ev := evP adv (tb q0.1)) (OCtx.evPad_sup (evO_sub adv (tb q0.1))) (ok2 (tb q0.1))
    (M adv) (Q adv) (fun r => .inr (tb q0.1, r)) q0
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl
  exact valid_of kindG embAG (M adv) (Q adv) (fun _ => rfl) rfl rfl rfl rfl rfl
    (fun q => (hR q).1) (fun q => (hR q).2.1) (fun q => (hR q).2.2.1) (fun q => (hR q).2.2.2.1)
    (fun q => (hR q).2.2.2.2)

/-! ## 4. `WF` -/

lemma prog2_new : ∀ k : Fin 10, ∀ b : Unit, ConeDemo.prog2[k.val]? ≠ some (.new b) := by decide

lemma prog2_ec : ∀ k : Fin 10, ∀ s0 s : Bool,
    ConeDemo.prog2[k.val]? = some (.ec s0 ()) → s ≠ s0 → decide (kindP k.val = s) = true := by
  decide

theorem wf : (M adv).WF where
  new_stb := fun k b h c s => by
    have hk : k < 10 := ConeDemo.lt_of_getElem? h
    exact absurd h (prog2_new ⟨k, hk⟩ b)
  ec_stb := fun k s0 b h c s hne => by
    have hk : k < 10 := ConeDemo.lt_of_getElem? h
    cases b
    exact prog2_ec ⟨k, hk⟩ s0 s h hne

/-! ## 5. The honest consequence for the output (stage 9's `out_closure`) -/

lemma hcov : ∀ k' < 8, ∀ (s' : Bool) (b' : Unit), (M adv).prog[k']? = some (.ec2 s' b') →
    ∃ o, oev o = k' := by
  intro k' hk' s' b' h
  change ConeDemo.prog2[k']? = _ at h
  interval_cases k' <;> simp [ConeDemo.prog2] at h
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

lemma hgauge : ∀ q ∈ gcones (M adv).prog 8 () false, (M adv).stb2 q = true ∧ q ∈ (X adv).del2 := by
  change ∀ q ∈ gcones ConeDemo.prog2 8 () false, _
  rw [ConeDemo.gauge2.1]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨rfl, by show ((0, false) : ℕ × Bool) ∈ ({(0, false), (0, true), (4, false), (4, true),
      (5, false), (5, true)} : Finset (ℕ × Bool)); decide⟩
  · exact ⟨rfl, by show ((5, false) : ℕ × Bool) ∈ ({(0, false), (0, true), (4, false), (4, true),
      (5, false), (5, true)} : Finset (ℕ × Bool)); decide⟩

/-- **outside `X.Final`, the X-sector output of the run has logical error 0** -/
theorem out_zero (F : Finset S) (hF : F ∉ (X adv).Final) :
    ((M adv).code2 false).lbit ((M adv).ye F 8) = 0 :=
  ((M adv).out_closure (Q adv) (valid adv) (X adv) oev (fun _ => rfl) rfl 8 false ()
    (Or.inl rfl) (hcov adv) ⟨2, rfl⟩ (hgauge adv)).1 F hF

theorem badX_sub : badX adv ⊆ (X adv).Final := by
  intro F hF
  by_contra h
  exact (Finset.mem_filter.mp hF).2 (out_zero adv F h)

theorem pr_mono {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) {A B : Finset (Finset S)} (h : A ⊆ B) :
    Pr P A ≤ Pr P B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun F _ _ => hP F

end Run

end Assembly

#print axioms Assembly.ctx_injT
#print axioms Assembly.ok2
#print axioms Assembly.evO_eq
#print axioms Assembly.valid
#print axioms Assembly.wf
#print axioms Assembly.out_zero

end FTQC
