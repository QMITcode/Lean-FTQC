/-
# Summary of the Lean development, stages 9-12: a circuit model and the end-to-end bound

`Main.lean` summarizes stages 1-8: the probabilistic closure theorem, with deterministic
hypotheses (the cone theorem, the filter rule, the acceptance rule, disjointness of sources).
This file restates what stages 9-12 add: a semantic model in which those hypotheses are
PROVED, and one concrete two-level Steane program for which nothing is left as a hypothesis
except the noise condition. Every statement below is a restatement or a `#check`; nothing new
is proved here.

The model ("binary pattern model"). A run is determined by the set `F` of faulty physical
locations and an adversary `adv` giving the Pauli error a faulty location inserts (it may
depend on all of `F`). Errors are tracked as X-type and Z-type patterns per block, relative
to the ideal run. Decoders are real syndrome decoders and are applied to the honest patterns;
nothing assumes that a decoder succeeded.

* Stage 9 (`Pattern`, `ConeSem`, `ConeTwo`, `ConeDemo`): programs of transversal CX, Steane
  error correction, decoded measurements, at one and two levels. `T1`/`E_D1` and `T3`/`O_D1`:
  an inner (outer) decoding event fails only if a consumed ancilla is junk or more than `t`
  coordinates (columns) are dirty in its cone. These are the two cone hypotheses of stage 6.
* Stage 10A (`SharedR`, `SharedTwoR`, `OuterConeR`, `ClosureColR`, `SteaneR`): the outer-tree
  and closure theorems under the sharing of sources that consecutive Steane corrections
  really have (`GoodCR`, `TreeHypR`).
* Stage 10B (`FactoryInner*`): the physical purification trees of the inner |0> and |+>:
  16-location preparation circuits, checks, postselection, up to K attempts. The filter rule
  (`sound`) and the acceptance rule (`accept_rule`) are proved from the semantics.
* Stage 11 (`FactoryOuter*`, `FactoryOuterS*`, `SteaneK*`): the same for the outer trees,
  whose blocks are encoded and whose locations are inner decoding events; their structural
  hypotheses; the event counts; the bound recomputed with the cones that retried outer
  checks need, `UqK ≤ 3450/10^15`.
* Stage 12 (`Assembly*`): one finite type `Assembly.S` of physical locations holding the
  program, three outer trees and every inner tree; every hypothesis of `TreeHypR` and
  `SkeletonK` proved for it.
-/
import Mathlib
import FTQC.Assembly.AssemblyMain

namespace FTQC

namespace Main

open Finset

/-! ## 9. The cone theorem, proved in the model -/

#check @ConeSem.Model.T1
#check @ConeSem.Model.E_D1
#check @ConeSem.Model.T2
#check @ConeSem.Model.T3
#check @ConeSem.Model.O_D1
#check @ConeSem.Model.out_closure
#check @ConeDemo.gauge1

/-! ## 10. Relaxed sharing; the filter and acceptance rules of the factories -/

#check @Columns.TwoLevelC.closure_treesR
#check @Columns.TwoLevelC.treeHypR_of_treeHypG
#check @FactoryInner.leaf_sound
#check @FactoryInner.sound_root
#check @FactoryInner.accept_rule
#check @FactoryInner.admN_zeroT
#check @FactoryInner.admN_plusT
#check @FactoryOuter.zero2_ideal
#check @FactoryOuter.gauge
#check @FactoryOuter.OCtx.sound_root
#check @FactoryOuter.OCtx.accept_rule
#check @FactoryOuter.OCtx.goodCR_of_num
#check @FactoryOuter.OCtx.B_base

/-! ## 11. The number -/

#check @SteaneK.UqK_val
#check @SteaneK.UqK_le
#check @SteaneK.admTG_zero2K
#check @SteaneK.admTG_plus2K
#check @SteaneK.steane_two_level_K

/-! ## 12. The assembled model -/

#check @Assembly.treeHypR
#check @Assembly.skel
#check @Assembly.valid
#check @Assembly.wf

/-- **The end-to-end bound for the two-level Steane example.** `Assembly.S` is a concrete
finite type of physical locations and `Assembly.M adv` the honest machine: the level-2
|0>_L and the two outer correction ancillas come from outer purification trees (three
attempts per check), every inner ancilla from an inner tree (four attempts per check), the
program applies one round of inner and outer Steane error correction, and the output is
decoded noiselessly (inner decoder per column, inner logical value, outer decoder, outer
logical value). For every adversary and every law on fault sets that is local-stochastic
with weight `10⁻⁶` at every location, the probability of an X-type logical error of the
output is at most `3.450 × 10⁻¹²`. There is no deterministic hypothesis. -/
theorem steane_circuit_bound (adv : Finset Assembly.S → Assembly.S → Bool → Bool → ZMod 2)
    {P : Finset Assembly.S → ℝ} (hP : ∀ F, 0 ≤ P F)
    (hLS : CoverAlgebra.LS P (fun _ => 1 / 10 ^ 6)) :
    CoverAlgebra.Pr P (univ.filter fun F =>
      ((Assembly.M adv).code2 false).lbit ((Assembly.M adv).ye F 8) ≠ 0) ≤ 3450 / 10 ^ 15 :=
  Assembly.steane_end_to_end adv hP hLS

/-- The Z sector: outside the final event the Z-type logical value of the output is a gauge
term, the logical value of an element of the outer normalizer carried by the level-2 |0>_L;
a logical Z acts trivially on that state. No zero statement holds (`ConeDemo.gauge1`). -/
theorem steane_circuit_Z (adv : Finset Assembly.S → Assembly.S → Bool → Bool → ZMod 2)
    (F : Finset Assembly.S) (hF : F ∉ (Assembly.X adv).Final) :
    ((Assembly.M adv).code2 true).lbit ((Assembly.M adv).ye F 9) =
      ((Assembly.M adv).code2 true).L ((Assembly.M adv).yC (Assembly.Q adv) F (0, true)) ∧
    (Assembly.M adv).yC (Assembly.Q adv) F (0, true) ∈ ((Assembly.M adv).code2 true).Nrm :=
  Assembly.steane_Z_gauge adv F hF

end Main

#print axioms Main.steane_circuit_bound
#print axioms Main.steane_circuit_Z

end FTQC
