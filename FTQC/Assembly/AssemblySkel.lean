/-
Stage 12, part 6: `SkeletonK tabK` for the run. The program event shapes come from the model's
cones (`AssemblyShape`), compared with `tabK.colEv` by `decide` (`evL_map`); the outer readings,
their counts and the delivered set by `decide`.
-/
import Mathlib
import FTQC.Assembly.AssemblyShape

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure Steane

/-- the program events (op indices) of outer event `o` -/
def evL (o : Fin 4) : List ℕ := (oecOf ConeDemo.prog2 (oev o)).evs

/-- **the machine-computed shapes of the program events equal the table `tabK.colEv`** -/
theorem evL_map : ∀ o : Fin 4, (evL o).map pshape = tabK.colEv (osec o) (okind o) := by decide

theorem evL_nodup : ∀ o : Fin 4, (evL o).Nodup := by decide

theorem evL_sec : ∀ o : Fin 4, ∀ k ∈ evL o, secAt ConeDemo.prog2 k = osec o := by decide

lemma evL_len (o : Fin 4) : (tabK.colEv (osec o) (okind o)).length = (evL o).length := by
  rw [← evL_map, List.length_map]

/-- the enumeration of the inner events of column `c` of outer event `o` -/
def evE (o : Fin 4) (c : Fin 7) : Fin (tabK.colEv (osec o) (okind o)).length ↪ Ev where
  toFun j := .inl ((evL o)[j.val]'(by rw [← evL_len]; exact j.2), c)
  inj' := by
    intro j j' h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff (evL_nodup o)).mp h.1)

lemma colEv_get (o : Fin 4) (j : Fin (tabK.colEv (osec o) (okind o)).length) :
    (tabK.colEv (osec o) (okind o)).get j = pshape ((evL o)[j.val]'(by rw [← evL_len]; exact j.2)) := by
  rw [List.get_eq_getElem, List.getElem_of_eq (evL_map o).symm, List.getElem_map]

theorem anc2_skel : ∀ o : Fin 4,
    (∀ b ∈ (oecOf ConeDemo.prog2 (oev o)).rds, b.2 = osec o) ∧
    (((oecOf ConeDemo.prog2 (oev o)).rds.map fun b => kind2 (tb b.1)).count true =
      (anc2K (osec o) (okind o)).1) ∧
    (((oecOf ConeDemo.prog2 (oev o)).rds.map fun b => kind2 (tb b.1)).count false =
      (anc2K (osec o) (okind o)).2) := by
  decide

/-- the delivered outer readings -/
def del2L : Finset (ℕ × Bool) := {(0, false), (0, true), (4, false), (4, true), (5, false), (5, true)}

theorem del_skel :
    (del2L.filter (fun b => (kind2 (tb b.1), b.2) = (true, false))).card = 1 ∧
    (del2L.filter (fun b => (kind2 (tb b.1), b.2) = (false, false))).card = 2 ∧
    (del2L.filter (fun b => (kind2 (tb b.1), b.2) = (true, true))).card = 1 ∧
    (del2L.filter (fun b => (kind2 (tb b.1), b.2) = (false, true))).card = 2 := by
  decide

section Run

variable (adv : Finset S → S → V)

/-- **the combinatorial skeleton of the run** -/
noncomputable def skel : SkeletonK tabK (X adv) w tA sA tB sB where
  k1 q := kindG q.1
  k2 q := kind2 (tb q.1)
  ev := evE
  w_eq := fun _ => rfl
  tA_eq := fun _ => rfl
  tB_eq := fun _ => rfl
  t1_eq := rfl
  t2_eq := rfl
  inner_eq := by
    intro o c
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change e ∈ evsAt o c ↔ _
    unfold evsAt
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
      exact ⟨⟨n, by rw [evL_len]; exact hn⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, List.getElem_mem _, rfl⟩
  ev_loc := by
    intro o c j i
    show ((M adv).Lc (ecOf ConeDemo.prog2 _) c i).card = _
    rw [prog_loc_card, colEv_get]
  ev_sec := by
    intro o c j a ha
    have ha' : a ∈ (M adv).Ac (ecOf ConeDemo.prog2 ((evL o)[j.val]'(by rw [← evL_len]; exact j.2))) c :=
      List.mem_dedup.mp ha
    show a.2 = _
    rw [(mem_Ac_prog adv ha').1]
    exact evL_sec o _ (List.getElem_mem _)
  ev_plus := by
    intro o c j
    rw [colEv_get]
    exact prog_plus adv _ c
  ev_zero := by
    intro o c j
    rw [colEv_get]
    exact prog_zero adv _ c
  anc2_sec := fun o => (anc2_skel o).1
  anc2_plus := fun o => (anc2_skel o).2.1
  anc2_zero := fun o => (anc2_skel o).2.2
  del_pX := del_skel.1
  del_zX := del_skel.2.1
  del_pZ := del_skel.2.2.1
  del_zZ := del_skel.2.2.2

end Run

end Assembly

end FTQC
