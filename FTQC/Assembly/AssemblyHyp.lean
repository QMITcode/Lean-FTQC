/-
Stage 12, part 4: every field of `TreeHypR` for the run, except `B_good` (the outer trees'
`GoodCR`, which is `AssemblyGood.lean`): the inner trees (from `inner_treeHypG`), the inner
events (`E_*`; factory events from `hyp_fields`, program events from the covers and T1), the
outer trees (`B_base`, `B_adm`, `eT2`-`emu2`) and the program's outer events (`O_*`; `O_D1`
from T3 with `WF`).
-/
import Mathlib
import FTQC.Assembly.AssemblyCov

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

section Run

variable (adv : Finset S → S → V)

/-! ## 0. Unfolding lemmas for `X` -/

@[simp] lemma X_Loc1_inl (r : ℕ × Fin 7) :
    (X adv).Loc1 (.inl r) = (M adv).Lc (ecOf ConeDemo.prog2 r.1) r.2 := rfl
@[simp] lemma X_anc1_inl (r : ℕ × Fin 7) :
    (X adv).anc1 (.inl r) = ((M adv).Ac (ecOf ConeDemo.prog2 r.1) r.2).dedup := rfl
@[simp] lemma X_Fail_inl (r : ℕ × Fin 7) : (X adv).Fail (.inl r) = (M adv).Fail (Q adv) r.1 r.2 := rfl
@[simp] lemma X_Loc1_inr (r : Fin 3 × OEv) : (X adv).Loc1 (.inr r) = LocF adv r.1 r.2 := rfl
@[simp] lemma X_anc1_inr (r : Fin 3 × OEv) : (X adv).anc1 (.inr r) = ancF adv r.1 r.2 := rfl
@[simp] lemma X_Fail_inr (r : Fin 3 × OEv) : (X adv).Fail (.inr r) = ∅ := rfl
@[simp] lemma X_J1 : (X adv).J1 = (M adv).J1 := rfl
@[simp] lemma X_D1 : (X adv).D1 = (M adv).D1 := rfl
@[simp] lemma X_t1 : (X adv).t1 = 1 := rfl
@[simp] lemma X_t2 : (X adv).t2 = 1 := rfl
lemma X_ev1_inr (b : Fin 3) (e : OEv) : (X adv).ev1 (.inr (b, e)) = evB adv b e := rfl
lemma X_ev1_fB (b : Fin 3) : (X adv).ev1 ∘ fB b = evB adv b := rfl

/-! ## 1. Inner trees -/

lemma w_nonneg : ∀ s, 0 ≤ w s := fun _ => by unfold w; positivity

lemma hwp : ∀ r : R1, ∀ ℓ ∈ locs (treeOf (kindG r)) [], w (embAG r ℓ) ≤ Steane.p :=
  fun _ _ _ => by unfold w Steane.p; exact le_refl _

theorem embAG_injOn (r : R1) : Set.InjOn (embAG r) (locs (treeOf (kindG r)) [] : Set Loc) := by
  intro ℓ hℓ ℓ' hℓ' h
  have hℓ1 : ℓ ∈ locs (treeOf (kindG r)) [] := Finset.mem_coe.mp hℓ
  have hℓ2 : ℓ' ∈ locs (treeOf (kindG r)) [] := Finset.mem_coe.mp hℓ'
  rcases r with ⟨k, c⟩ | ⟨b, r⟩
  · by_cases hk : (k, c) ∈ progRds
    · have h' : embG (.pin k c ℓ) = embG (.pin k c ℓ') := by
        have := h; simp only [embAG, if_pos hk] at this; exact this
      have := embG_injOn (pin_mem_Univ hk hℓ1) (pin_mem_Univ hk hℓ2) h'
      cases this; rfl
    · have h' : embG (.dum ℓ) = embG (.dum ℓ') := by
        have := h; simp only [embAG, if_neg hk] at this; exact this
      have := embG_injOn (dum_mem_Univ hℓ1) (dum_mem_Univ hℓ2) h'
      cases this; rfl
  · by_cases hr : r ∈ oRds (tree b) []
    · have h' : embG (.fac b (.inr (r, ℓ))) = embG (.fac b (.inr (r, ℓ'))) := by
        have := h; simp only [embAG, if_pos hr] at this; exact this
      have := embG_injOn (fac_mem_Univ (OCtx.inr_mem_TLs (X := ctx (fun _ _ _ _ => 0) b) hr hℓ1))
        (fac_mem_Univ (OCtx.inr_mem_TLs (X := ctx (fun _ _ _ _ => 0) b) hr hℓ2)) h'
      cases this; rfl
    · have h' : embG (.dum ℓ) = embG (.dum ℓ') := by
        have := h; simp only [embAG, if_neg hr] at this; exact this
      have := embG_injOn (dum_mem_Univ hℓ1) (dum_mem_Univ hℓ2) h'
      cases this; rfl


/-! ## 2. Inner events -/

theorem E_nodup : ∀ e, ((X adv).anc1 e).Nodup := by
  rintro (r | ⟨b, e⟩)
  · exact List.nodup_dedup _
  · show (ancF adv b e).Nodup
    unfold ancF
    split_ifs with he
    · exact ((OCtx.hyp_fields (ctx_injT adv b) he).1).map (lift_injective b)
    · exact List.nodup_nil

lemma CoordAt_disj {i i' : Fin 7} (h : i ≠ i') (g : GLoc) (h1 : CoordAt i g) (h2 : CoordAt i' g) :
    False := by
  rcases h1 with ⟨κ, c, rfl⟩ | ⟨b, o, rfl, ho⟩ <;> rcases h2 with ⟨κ', c', h2⟩ | ⟨b', o', h2, ho'⟩
  · simp only [GLoc.prog.injEq] at h2; exact h h2.2.2
  · cases h2
  · cases h2
  · simp only [GLoc.fac.injEq, Sum.inl.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact h (ho.symm.trans ho')

theorem E_loc : ∀ e i i', i ≠ i' → Disjoint ((X adv).Loc1 e i) ((X adv).Loc1 e i') := by
  rintro (⟨k, c⟩ | ⟨b, e⟩) i i' hii
  · exact disj_Cov (Lc_coord adv k c i) (Lc_coord adv k c i') (CoordAt_disj hii)
  · show Disjoint (LocF adv b e i) (LocF adv b e i')
    unfold LocF
    split_ifs with he
    · exact (OCtx.hyp_fields (ctx_injT adv b) he).2.1 i i' hii
    · exact disjoint_empty_left _

theorem E_locanc : ∀ e, ∀ a ∈ (X adv).anc1 e, ∀ i, Disjoint ((X adv).Loc1 e i) ((X adv).R1 a) := by
  rintro (⟨k, c⟩ | ⟨b, e⟩) a ha i
  · have ha' : a ∈ (M adv).Ac (ecOf ConeDemo.prog2 k) c := List.mem_dedup.mp ha
    refine disj_Cov (Lc_coord adv k c i) (Ac_R1_Cov adv ha') ?_
    intro g h1 h2
    obtain ⟨h2, -⟩ := h2
    rcases a with ⟨⟨k', c'⟩ | ⟨b', r'⟩, s⟩
    · obtain ⟨ℓ, rfl⟩ := h2
      rcases h1 with ⟨κ, c, h⟩ | ⟨b, o, h, -⟩ <;> cases h
    · obtain ⟨ℓ, rfl⟩ := h2
      rcases h1 with ⟨κ, c, h⟩ | ⟨b, o, h, -⟩ <;> cases h
  · change a ∈ ancF adv b e at ha
    show Disjoint (LocF adv b e i) _
    unfold ancF at ha
    unfold LocF
    split_ifs at ha ⊢ with he
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact (OCtx.hyp_fields (ctx_injT adv b) he).2.2.1 a' ha' i
    · exact absurd ha (List.not_mem_nil)

theorem E_ancdisj : ∀ e, ∀ a ∈ (X adv).anc1 e, ∀ b ∈ (X adv).anc1 e, a ≠ b →
    Disjoint ((X adv).R1 a) ((X adv).R1 b) := by
  rintro (⟨k, c⟩ | ⟨b0, e⟩) a ha a' ha' hne
  · have h1 : a ∈ (M adv).Ac (ecOf ConeDemo.prog2 k) c := List.mem_dedup.mp ha
    have h2 : a' ∈ (M adv).Ac (ecOf ConeDemo.prog2 k) c := List.mem_dedup.mp ha'
    have hs : a.2 = a'.2 := (mem_Ac_prog adv h1).1.trans (mem_Ac_prog adv h2).1.symm
    have hr : a.1 ≠ a'.1 := fun h => hne (Prod.ext h hs)
    exact disj_Cov (Ac_R1_Cov adv h1) (Ac_R1_Cov adv h2) fun g g1 g2 => RdAt_disj hr g g1.1 g2.1
  · change a ∈ ancF adv b0 e at ha
    change a' ∈ ancF adv b0 e at ha'
    unfold ancF at ha ha'
    split_ifs at ha ha' with he
    · obtain ⟨a1, ha1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨a2, ha2, rfl⟩ := List.mem_map.mp ha'
      exact (OCtx.hyp_fields (ctx_injT adv b0) he).2.2.2 a1 ha1 a2 ha2
        (fun h => hne (by rw [h]))
    · exact absurd ha (List.not_mem_nil)

theorem E_D1 : ∀ e, ∀ F ∈ (X adv).Fail e, (∃ a ∈ (X adv).anc1 e, F ∈ (X adv).J1 a) ∨
    (X adv).t1 < (dirtSet ((X adv).Loc1 e) ((X adv).anc1 e) (X adv).D1 F).card := by
  rintro (⟨k, c⟩ | ⟨b, e⟩) F hF
  · have h := (M adv).T1 (Q adv) (valid adv) k c F hF
    have ht : ((M adv).code (secAt (M adv).prog k)).t = 1 := rfl
    rw [ht] at h
    rcases h with ⟨a, ha, hJ⟩ | h
    · exact Or.inl ⟨a, List.mem_dedup.mpr ha, hJ⟩
    · right
      simp only [X_t1, X_Loc1_inl, X_anc1_inl, X_D1]
      convert h using 2
      unfold dirtSet
      apply Finset.filter_congr
      intro i _
      simp only [List.mem_dedup]
      exact Iff.rfl
  · exact absurd hF (Finset.notMem_empty _)

/-! ## 3. Outer trees -/

theorem B_base : ∀ q, ∀ a b : SAddr (Fin 7), a ≠ b →
    Disjoint ((((oc adv) q).toOCone.ph (X adv).ev1).base a)
      ((((oc adv) q).toOCone.ph (X adv).ev1).base b) :=
  fun q => OCtx.B_base_mapE (ctx_injT adv (tb q.1)) (fB (tb q.1)) (X adv).ev1

theorem adm_tree (b : Fin 3) : AdmTG (tree b) := by
  fin_cases b
  · exact admTG_zero2K
  · exact admTG_plus2K
  · exact admTG_zero2K

lemma ph_oc (q : ℕ × Bool) : ((oc adv) q).toOCone.ph (X adv).ev1 = phB adv (tb q.1) := by
  show ((((ctx adv (tb q.1)).ocT (tree (tb q.1))).mapE (fB (tb q.1))).toOCone.ph (X adv).ev1) = _
  rw [ph_mapE]; rfl

lemma blkT_oc (q : ℕ × Bool) :
    blkT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget [] = blkB adv (tb q.1) := by
  rw [ph_oc]
  exact (OCtx.blkT_ocT_congr (X := ctx adv (tb q.1)) (t := tree (tb q.1))
    (fun e he => OCtx.evPad_eq e he) rfl).symm

theorem eT2 : ∀ q, (X adv).T2 q = oldT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget [] :=
  fun q => by rw [ph_oc]; rfl
theorem eL2 : ∀ q, (X adv).L2 q = lastT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget [] :=
  fun q => by rw [ph_oc]; rfl
theorem eJ2 : ∀ q, (X adv).J2 q = (blkT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget []).1 (sB q) :=
  fun q => by rw [blkT_oc]; rfl
theorem eD2 : ∀ q, (X adv).D2 q = fun c =>
    (blkT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget []).2.1 (sB q) c ∪
    (blkT (((oc adv) q).toOCone.ph (X adv).ev1) (tB q).forget []).2.2 (sB q) c :=
  fun q => by rw [blkT_oc]; rfl

/-! ## 4. The program's outer events -/

theorem anc2_static : ∀ o : Fin 4,
    (oecOf ConeDemo.prog2 (oev o)).rds.Nodup ∧
    (∀ a ∈ (oecOf ConeDemo.prog2 (oev o)).rds, ∀ b ∈ (oecOf ConeDemo.prog2 (oev o)).rds,
      a ≠ b → tb a.1 ≠ tb b.1) ∧
    (∀ b ∈ (oecOf ConeDemo.prog2 (oev o)).rds, b ∈ ({(0, false), (0, true), (4, false), (4, true),
      (5, false), (5, true)} : Finset (ℕ × Bool))) := by
  decide

theorem O_nodup : ∀ o, ((X adv).anc2 o).Nodup := fun o => (anc2_static o).1

theorem O_del : ∀ o, ∀ b ∈ (X adv).anc2 o, b ∈ (X adv).del2 := fun o => (anc2_static o).2.2

lemma FacAt_of_Old {b : Fin 3} {g : GLoc} (h : OldAt b g) : FacAt b g := by
  obtain ⟨y, rfl, -⟩ := h; exact ⟨y, rfl⟩
lemma FacAt_of_Last {b : Fin 3} {c : Fin 7} {g : GLoc} (h : LastAt b c g) : FacAt b g := by
  obtain ⟨y, rfl, -⟩ := h; exact ⟨y, rfl⟩
lemma FacAt_disj {b b' : Fin 3} (h : b ≠ b') (g : GLoc) (h1 : FacAt b g) (h2 : FacAt b' g) : False := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨y', h2⟩ := h2
  simp only [GLoc.fac.injEq] at h2; exact h h2.1

theorem O_ancdisj : ∀ o, ∀ a ∈ (X adv).anc2 o, ∀ b ∈ (X adv).anc2 o, a ≠ b →
    LDisj (X adv).T2 (X adv).L2 a b := by
  intro o a ha b hb hab
  have hne := (anc2_static o).2.1 a ha b hb hab
  have hT := fun q : ℕ × Bool => (T2_Cov adv (tb q.1)).weak fun _ h => FacAt_of_Old h
  have hL := fun (q : ℕ × Bool) (c : Fin 7) => (L2_Cov adv (tb q.1) c).weak fun _ h => FacAt_of_Last h
  exact ⟨disj_Cov (hT a) (hT b) (FacAt_disj hne), fun c => disj_Cov (hT a) (hL b c) (FacAt_disj hne),
    fun c => disj_Cov (hL a c) (hT b) (FacAt_disj hne),
    fun c c' _ => disj_Cov (hL a c) (hL b c') (FacAt_disj hne)⟩

theorem O_cone : ∀ o c, ∀ e ∈ (X adv).inner2 o c, (X adv).RegE e ⊆ (X adv).Col o c := by
  intro o c e he
  change e ∈ evsAt o c at he
  unfold evsAt at he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  show regP adv (k, c) ⊆ ((oecOf ConeDemo.prog2 (oev o)).evs.map fun k => (k, c)).toFinset.biUnion
    (regP adv)
  exact Finset.subset_biUnion_of_mem (regP adv)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩))

theorem Col_Cov (o : Fin 4) (c : Fin 7) : Cov (ColAt c) ((X adv).Col o c) := by
  refine Cov_biUnion fun r hr => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  exact regP_col adv (k, c)

theorem O_coldisj : ∀ o c c', c ≠ c' → Disjoint ((X adv).Col o c) ((X adv).Col o c') := by
  intro o c c' hcc
  refine disj_Cov (Col_Cov adv o c) (Col_Cov adv o c') ?_
  intro g h1 h2
  rcases h1 with (⟨κ, i, rfl⟩ | ⟨k, ℓ, rfl⟩) | ⟨b, y, rfl, hy⟩
  · rcases h2 with (⟨κ', i', h⟩ | ⟨k', ℓ', h⟩) | ⟨b', y', h, -⟩
    · simp only [GLoc.prog.injEq] at h; exact hcc h.2.1
    · cases h
    · cases h
  · rcases h2 with (⟨κ', i', h⟩ | ⟨k', ℓ', h⟩) | ⟨b', y', h, -⟩
    · cases h
    · simp only [GLoc.pin.injEq] at h; exact hcc h.2.1
    · cases h
  · rcases h2 with (⟨κ', i', h⟩ | ⟨k', ℓ', h⟩) | ⟨b', y', h, hy'⟩
    · cases h
    · cases h
    · simp only [GLoc.fac.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases hy with hy | ⟨k, hy⟩ <;> rcases hy' with hy' | ⟨k', hy'⟩ <;> rw [hy] at hy' <;>
        simp at hy' <;> exact hcc (by first | exact hy' | exact hy'.2)

theorem O_oldcol : ∀ o, ∀ b ∈ (X adv).anc2 o, ∀ c, Disjoint ((X adv).Col o c) ((X adv).T2 b) := by
  intro o b hb c
  refine disj_Cov (Col_Cov adv o c) (T2_Cov adv (tb b.1)) ?_
  intro g h1 h2
  obtain ⟨y, rfl, hy⟩ := h2
  rcases h1 with (⟨κ, i, h⟩ | ⟨k, ℓ, h⟩) | ⟨b', y', h, hy'⟩
  · cases h
  · cases h
  · simp only [GLoc.fac.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rcases hy' with hy' | ⟨k, hy'⟩ <;> rw [hy'] at hy <;> simp [SAddr.pos] at hy

theorem O_lastcol : ∀ o, ∀ b ∈ (X adv).anc2 o, ∀ c c', c ≠ c' →
    Disjoint ((X adv).Col o c) ((X adv).L2 b c') := by
  intro o b hb c c' hcc
  refine disj_Cov (Col_Cov adv o c) (L2_Cov adv (tb b.1) c') ?_
  intro g h1 h2
  obtain ⟨y, rfl, hy⟩ := h2
  rcases h1 with (⟨κ, i, h⟩ | ⟨k, ℓ, h⟩) | ⟨b', y', h, hy'⟩
  · cases h
  · cases h
  · simp only [GLoc.fac.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rcases hy with hy | ⟨k, hy⟩ <;> rcases hy' with hy' | ⟨k', hy'⟩ <;> rw [hy] at hy' <;>
      simp at hy' <;> exact hcc (by first | exact hy'.symm | exact hy'.2.symm)

theorem O_D1 : ∀ o, ∀ F ∈ (X adv).Exc o, (∃ b ∈ (X adv).anc2 o, F ∈ (X adv).J2 b) ∨
    (X adv).t2 < (univ.filter (fun c => (∃ e ∈ (X adv).inner2 o c, F ∈ (X adv).Fail e ∨
      ∃ a ∈ (X adv).anc1 e, F ∈ (X adv).J1 a) ∨ ∃ b ∈ (X adv).anc2 o, F ∈ (X adv).D2 b c)).card := by
  intro o F hF
  have h := (M adv).T3 (Q adv) (valid adv) (wf adv) (oev o) F hF
  have ht : ((M adv).code2 (secAt (M adv).prog (oev o))).t = 1 := rfl
  rw [ht] at h
  rcases h with ⟨q, hq, hJ⟩ | h
  · exact Or.inl ⟨q, hq, hJ⟩
  · right
    rw [X_t2]
    convert h using 2
    unfold Model.odirt
    apply Finset.filter_congr
    intro c _
    change ((∃ e ∈ evsAt o c, _) ∨ _) ↔ _
    unfold evsAt
    simp only [List.mem_toFinset, List.mem_map, exists_exists_and_eq_and, X_Fail_inl,
      X_anc1_inl, List.mem_dedup, X_J1]
    rfl

/-! ## 5. Everything but `B_good` -/

/-- **`TreeHypR` of the run from the outer trees' `GoodCR`** -/
theorem treeHypR_of (hB : ∀ q, GoodCR ((oc adv) q) (X adv).ev1 (X adv).RegE ((X adv).v w) (tB q) []) :
    (X adv).TreeHypR w (tA) (phA adv) sA tB (oc adv) sB := by
  have hI := inner_treeHypG kindG embAG adv (X adv) w w_nonneg hwp embAG_injOn rfl rfl rfl rfl rfl
  exact {
  w_nonneg := w_nonneg
  A_base := hI.1
  A_adm := hI.2.1
  A_good := hI.2.2.1
  eR1 := hI.2.2.2.1
  eJ1 := hI.2.2.2.2.1
  eD1 := hI.2.2.2.2.2.1
  epi1 := hI.2.2.2.2.2.2.1
  emu1 := hI.2.2.2.2.2.2.2
  E_nodup := E_nodup adv
  E_loc := E_loc adv
  E_locanc := E_locanc adv
  E_ancdisj := E_ancdisj adv
  E_D1 := E_D1 adv
  B_base := B_base adv
  B_adm := fun q => adm_tree (tb q.1)
  B_good := hB
  eT2 := eT2 adv
  eL2 := eL2 adv
  eJ2 := eJ2 adv
  eD2 := eD2 adv
  epi2 := fun _ => rfl
  emu2 := fun _ => rfl
  O_nodup := O_nodup adv
  O_ancdisj := O_ancdisj adv
  O_cone := O_cone adv
  O_coldisj := O_coldisj adv
  O_oldcol := O_oldcol adv
  O_lastcol := O_lastcol adv
  O_del := O_del adv
  O_D1 := O_D1 adv }

end Run

end Assembly

#print axioms Assembly.treeHypR_of

end FTQC
