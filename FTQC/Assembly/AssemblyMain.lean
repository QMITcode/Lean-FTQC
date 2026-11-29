/-
Stage 12, part 8: THE END-TO-END THEOREM for the one concrete run.

The run: the program `ConeDemo.prog2` (two-level Steane, outer Steane code over 7 columns,
inner Steane code), its three outer readings (op 0: |0>_L of Q, op 4: |+>_L, op 5: |0>_L)
delivered by the outer purification trees `zero2K tabK` / `plus2K tabK` (K = 3 at every node),
every inner reading (the program's EC ancillas and those inside the outer trees) delivered by
`zeroT` / `plusT` (K = 4); one finite location type `S`, one adversary `adv`, one fault set `F`.

* `treeHypR`: every field of `TreeHypR` holds for the run (no hypothesis).
* `skel`: `SkeletonK tabK` holds for the run (no hypothesis).
* `steane_end_to_end`: for every adversary and every local-stochastic law with weights 10⁻⁶,
  the probability that the hierarchical decoding of the output block Q in the X sector has a
  logical error is at most 3450 / 10^15.
* `steane_Z_gauge`: outside the same final event, the Z-sector logical value of the output is
  the logical value of the outer frame of the |0>_L of op 0 in Z, an element of the outer `Nrm`
  (a gauge term; stage 9 F1: no zero statement holds for Z).
-/
import Mathlib
import FTQC.Assembly.AssemblyGood

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

lemma not_final {S' I' Cc' ι' Q1' Q2' Ω' : Type*} [DecidableEq S'] [Fintype S'] [DecidableEq I']
    [Fintype I'] [DecidableEq Cc'] [Fintype Cc'] [DecidableEq Q1'] [DecidableEq Q2'] [Fintype Ω']
    {Y : TwoLevelC S' I' Cc' ι' Q1' Q2' Ω'} {F : Finset S'} (hF : F ∉ Y.Final) :
    (∀ b ∈ Y.del2, F ∉ Y.J2 b) ∧ ∀ o, F ∉ Y.Exc o := by
  have h : ¬ ((∃ b ∈ Y.del2, F ∈ Y.J2 b) ∨ ∃ o, F ∈ Y.Exc o) := fun h =>
    hF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  push Not at h
  exact h

section Run

variable (adv : Finset S → S → V)

/-- **every field of `TreeHypR` holds for the run** -/
theorem treeHypR : (X adv).TreeHypR w tA (phA adv) sA tB (oc adv) sB :=
  treeHypR_of adv (B_good adv)

/-- **the closure bound for the run** -/
theorem final_le {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P (X adv).Final ≤ 3450 / 10 ^ 15 :=
  steane_two_level_K (skel adv) (treeHypR adv) hP hLS

end Run

/-- **THE END-TO-END THEOREM.** For the concrete run (finite location type `S`, the program
`prog2` with its outer readings delivered by the honest outer purification trees and every
inner reading by the honest inner trees), for every adversary `adv` (the Pauli inserted by a
faulty location) and every law `P` on fault sets that is local-stochastic with weight `10⁻⁶`
at every location: the probability of the fault sets `F` for which the hierarchical decoding of
the output block (inner decoder per column, inner logical value, outer decoder, outer logical
value) in the X sector has a logical error is at most `3450 / 10^15`. -/
theorem steane_end_to_end (adv : Finset S → S → Bool → Bool → ZMod 2)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : CoverAlgebra.LS P (fun _ => 1 / 10 ^ 6)) :
    CoverAlgebra.Pr P (univ.filter fun F => ((M adv).code2 false).lbit ((M adv).ye F 8) ≠ 0) ≤
      3450 / 10 ^ 15 :=
  (pr_mono hP (badX_sub adv)).trans (final_le adv hP hLS)

/-- **The Z sector (a gauge term).** Outside the final event of the closure theorem (the same
event as above), the Z-sector logical value of the decoded output (op 9) equals the outer
logical value of the outer frame of the zero2 reading of op 0 in Z, and that frame lies in the
outer `Nrm`; the plus2 reading of op 4, the other gauge reading, contributes 0. -/
theorem steane_Z_gauge (adv : Finset S → S → Bool → Bool → ZMod 2) (F : Finset S)
    (hF : F ∉ (X adv).Final) :
    ((M adv).code2 true).lbit ((M adv).ye F 9) =
      ((M adv).code2 true).L ((M adv).yC (Q adv) F (0, true)) ∧
    (M adv).yC (Q adv) F (0, true) ∈ ((M adv).code2 true).Nrm := by
  have hF' := not_final hF
  obtain ⟨hJ, hE⟩ := hF'
  have hJ0 : F ∉ (M adv).J2 (0, true) := hJ (0, true) (by
    show ((0, true) : ℕ × Bool) ∈ ({(0, false), (0, true), (4, false), (4, true), (5, false),
      (5, true)} : Finset (ℕ × Bool)); decide)
  have hJ4 : F ∉ (M adv).J2 (4, true) := hJ (4, true) (by
    show ((4, true) : ℕ × Bool) ∈ ({(0, false), (0, true), (4, false), (4, true), (5, false),
      (5, true)} : Finset (ℕ × Bool)); decide)
  have h := (M adv).out_logical_eq (Q adv) F 9 true () (Or.inl rfl) (fun k' hk' s' b' h => by
    rcases Nat.lt_or_ge k' 8 with hlt | hge
    · obtain ⟨o, rfl⟩ := hcov adv k' hlt s' b' h
      exact hE o
    · have : k' = 8 := by omega
      subst this
      change ConeDemo.prog2[8]? = _ at h
      simp [ConeDemo.prog2] at h) (hE 3)
  have hg : gcones (M adv).prog 9 () true = [(0, true), (4, true)] := ConeDemo.gauge2.2
  rw [hg] at h
  have h4 : ((M adv).code2 true).L ((M adv).yC (Q adv) F (4, true)) = 0 :=
    ((M adv).code2 true).L_stb ((valid adv).o_stb (4, true) F hJ4 rfl)
  refine ⟨?_, (valid adv).o_nrm (0, true) F hJ0⟩
  rw [h]
  simp [h4]

end Assembly

#print axioms Assembly.treeHypR
#print axioms Assembly.final_le
#print axioms Assembly.steane_end_to_end
#print axioms Assembly.steane_Z_gauge

end FTQC
