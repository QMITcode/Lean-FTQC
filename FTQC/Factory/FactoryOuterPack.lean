/-
Stage 11A, part 5: the delivered outer ancilla packaged for the stage-9 program model
(the fields `c2_nrm`, `c2_dirt`, `o_nrm`, `o_stb`, `o_dirt` of `ConeSem.Model.Valid` at the
outer reading that consumes the root block of the tree), and the static cones of the check step
(the shapes of the step events).

* `oyR`: the outer small part of the root block (a chosen `d` of `sound_root`; `0` on junk).
* `root_valid`: for every stage-9 model `M` (any program, any reading type `R1g` into which the
  tree's readings are mapped by `ρ`, preserving `J1`, `D1`) whose outer reading `q0` is the root
  block of the tree (honest pattern `blk2.1`, small part `blk2.1 + blk2.2`, outer small part
  `oyR`, `K2loc`/`K2anc` = the latest-step cone `stat` of the root, `J2`/`D2` = the `blkT`
  events, stabilizer-type iff `kind2 = q0.2`, codes = Steane at both levels), the five reading
  fields of `Valid` at `q0` hold.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedTwoG
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Columns.OuterConeR
import FTQC.Columns.ClosureColR
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf
import FTQC.Factory.FactoryOuterModel
import FTQC.Factory.FactoryOuterStep
import FTQC.Factory.FactoryOuterTree

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3 CoverAlgebra FilterCalculus Shared Columns

/-! ## 1. The static cones of the check step -/

/-- **The cones of the three step events** (`cones.Flow`'s step programs): partner measurement
(op 3), survivor ECa (op 4), survivor ECb (op 5), for a check of sector X (`false`) and Z
(`true`). `k2` entries `(0, s)` / `(1, s)` are the latest-step cones of the survivor / partner
input in sector `s`. -/
theorem step_cones :
    ecOf (stepProg false) 3 = ⟨[(2, false), (3, true)], [], [(1, false), (0, false)]⟩ ∧
    ecOf (stepProg false) 4 = ⟨[(2, false), (4, false), (4, true)], [(4, false)], [(0, false)]⟩ ∧
    ecOf (stepProg false) 5 = ⟨[(2, false), (4, false), (5, false), (5, true)],
      [(4, true), (5, true)], [(0, true), (1, true)]⟩ ∧
    ecOf (stepProg true) 3 = ⟨[(2, false), (3, true)], [], [(1, true), (0, true)]⟩ ∧
    ecOf (stepProg true) 4 = ⟨[(2, false), (4, false), (4, true)], [(4, false)],
      [(0, false), (1, false)]⟩ ∧
    ecOf (stepProg true) 5 = ⟨[(2, false), (4, false), (5, false), (5, true)],
      [(4, true), (5, true)], [(0, true)]⟩ := by
  decide

/-- the survivor's latest-step cone at the end of the step (no outer-reading part) -/
theorem step_last : ∀ x : Bool,
    cones (stepProg x) 6 false false = ⟨[(4, false), (4, true), (5, false)],
      [(4, false), (5, false)], []⟩ ∧
    cones (stepProg x) 6 false true = ⟨[(5, false), (5, true)], [(5, true)], []⟩ := by
  decide

/-! ## 2. The outer split of the root block, packaged -/

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

open Classical in
/-- the outer small part of the root block (a chosen split; `0` when there is none, e.g. on
junk) -/
noncomputable def oyR (t : T2T) (ev : OEv → Finset (Finset S)) (F : Finset S) (s : Bool) :
    Fin 7 → ZMod 2 :=
  if h : ∃ d : Fin 7 → ZMod 2, (fun c => Steane.par ((X.blk2 t []).2 F c s)) + d ∈
      triv X.kind2 s ∧ ∀ c, d c ≠ 0 → F ∈ (blkT (X.phT t ev) t.forget []).2.1 s c ∪
        (blkT (X.phT t ev) t.forget []).2.2 s c then h.choose else 0

variable {X}

theorem root_o {t : T2T} {ev : OEv → Finset (Finset S)} (hev : ∀ e, X.evO t e ⊆ ev e)
    (hOK : OK2 X.kind2 t) (F : Finset S) (s : Bool)
    (hF : F ∉ (blkT (X.phT t ev) t.forget []).1 s) :
    (fun c => Steane.par ((X.blk2 t []).2 F c s)) + X.oyR t ev F s ∈ triv X.kind2 s ∧
      ∀ c, X.oyR t ev F s c ≠ 0 → F ∈ (blkT (X.phT t ev) t.forget []).2.1 s c ∪
        (blkT (X.phT t ev) t.forget []).2.2 s c := by
  have h := (X.sound_root hev hOK).2 F s hF
  unfold oyR
  rw [dif_pos h]
  exact h.choose_spec

/-- **The reading fields of `Valid` for an outer reading that consumes the root block.** -/
theorem root_valid {t : T2T} {ev : OEv → Finset (Finset S)} (hev : ∀ e, X.evO t e ⊆ ev e)
    (hOK : OK2 X.kind2 t)
    {R1g : Type*} [DecidableEq R1g] {B : Type} [DecidableEq B]
    (M : Model S (Fin 7) (Fin 7) R1g B) (Q : Split S (Fin 7) (Fin 7) R1g) (ρ : ORd → R1g)
    (q0 : ℕ × Bool)
    (hcode : ∀ s, M.code s = Steane.code) (hcode2 : ∀ s, M.code2 s = Steane.code)
    (hJ1 : ∀ r s, M.J1 (ρ r, s) = J1f X.kA X.embA X.adv (r, s))
    (hD1 : ∀ r s, M.D1 (ρ r, s) = D1f X.kA X.embA X.adv (r, s))
    (hinp : ∀ c F, M.inp2 q0 c F = (X.blk2 t []).1 F c q0.2)
    (hd2 : ∀ c F, Q.d2 q0 c F = (X.blk2 t []).1 F c q0.2 + (X.blk2 t []).2 F c q0.2)
    (hK2loc : ∀ c i, M.K2loc q0 c i = (X.stat t []).1 c q0.2 i)
    (hK2anc : ∀ c, M.K2anc q0 c = ((X.stat t []).2 c q0.2).map fun a => (ρ a.1, a.2))
    (hJ2 : M.J2 q0 = (blkT (X.phT t ev) t.forget []).1 q0.2)
    (hD2 : ∀ c, M.D2 q0 c = (blkT (X.phT t ev) t.forget []).2.1 q0.2 c ∪
      (blkT (X.phT t ev) t.forget []).2.2 q0.2 c)
    (hoy : ∀ F, Q.oy q0 F = X.oyR t ev F q0.2)
    (hstb2 : M.stb2 q0 = decide (X.kind2 = q0.2)) :
    (∀ c F, (∀ a ∈ M.K2anc q0 c, F ∉ M.J1 a) → M.oC Q F q0 c ∈ (M.code q0.2).Nrm) ∧
    (∀ c F i, (∀ a ∈ M.K2anc q0 c, F ∉ M.J1 a) → Q.d2 q0 c F i ≠ 0 →
      (∃ ℓ ∈ M.K2loc q0 c i, ℓ ∈ F) ∨ ∃ a ∈ M.K2anc q0 c, F ∈ M.D1 a i) ∧
    (∀ F, F ∉ M.J2 q0 → M.yC Q F q0 ∈ (M.code2 q0.2).Nrm) ∧
    (∀ F, F ∉ M.J2 q0 → M.stb2 q0 = true → M.yC Q F q0 ∈ (M.code2 q0.2).Stb) ∧
    (∀ F c, F ∉ M.J2 q0 → Q.oy q0 F c ≠ 0 → F ∈ M.D2 q0 c) := by
  have hC := (X.sound_root hev hOK).1
  have hoC : ∀ c F, M.oC Q F q0 c = (X.blk2 t []).2 F c q0.2 := by
    intro c F
    unfold Model.oC
    rw [hinp, hd2, pi_add_self_left]
  have hNJ : ∀ c F, (∀ a ∈ M.K2anc q0 c, F ∉ M.J1 a) →
      ∀ a ∈ (X.stat t []).2 c q0.2, F ∉ J1f X.kA X.embA X.adv a := by
    intro c F h a ha
    have h' := h (ρ a.1, a.2) (by rw [hK2anc]; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
    rwa [hJ1] at h'
  have hY : ∀ F, M.yC Q F q0 = (fun c => Steane.par ((X.blk2 t []).2 F c q0.2)) +
      X.oyR t ev F q0.2 := by
    intro F
    unfold Model.yC Model.Yv
    rw [hoy]
    congr 1
    funext c
    rw [hoC, hcode]
    rfl
  refine ⟨fun c F h => ?_, fun c F i h hi => ?_, fun F hF => ?_, fun F hF hs => ?_,
    fun F c hF hc => ?_⟩
  · rw [hoC, hcode]; exact (hC F c q0.2 (hNJ c F h)).1
  · rw [hd2] at hi
    rcases (hC F c q0.2 (hNJ c F h)).2 i hi with ⟨ℓ, hℓ, hF⟩ | ⟨a, ha, hF⟩
    · exact Or.inl ⟨ℓ, by rw [hK2loc]; exact hℓ, hF⟩
    · refine Or.inr ⟨(ρ a.1, a.2), by rw [hK2anc]; exact List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [hD1]; exact hF
  · rw [hJ2] at hF
    rw [hY, hcode2]
    exact triv_le_nrm _ _ (root_o hev hOK F q0.2 hF).1
  · rw [hJ2] at hF
    rw [hstb2] at hs
    have h := (root_o hev hOK F q0.2 hF).1
    rw [triv_stb (of_decide_eq_true hs)] at h
    rw [hY, hcode2]; exact h
  · rw [hJ2] at hF
    rw [hoy] at hc
    rw [hD2]
    exact (root_o hev hOK F q0.2 hF).2 c hc

end OCtx

end FactoryOuter

#print axioms FactoryOuter.step_cones
#print axioms FactoryOuter.step_last
#print axioms FactoryOuter.OCtx.root_o
#print axioms FactoryOuter.OCtx.root_valid

end FTQC
