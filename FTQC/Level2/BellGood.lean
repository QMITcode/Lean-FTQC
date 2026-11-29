/-
# Level 2: the good fault sets of the level-2 Bell-pair check

The kernel checks behind `fail2_le` for `C2`: the correction steps (`stepsOK`, `targetsOK`),
the blocks at the macro boundaries (`blocksOK`), and at level 1 the trivial sectors (`trivOK`)
and the range of the rows. Then `C2_fail_le`: the failure probability of the level-2 decoder is
at most the probability of `Bad2`.
-/
import FTQC.Level2.Good2
import FTQC.Level2.BellDetsC

set_option maxRecDepth 200000

namespace FTQC

namespace Q

namespace L2

theorem C2_steps : stepsOK C2 (gsteps Bell1.circ) = true := by decide +kernel

theorem C2_blocks : blocksOK Bell1.circ C2 = true := by decide +kernel

theorem C2_targets : targetsOK C2 (gsteps Bell1.circ) = true := by decide +kernel

theorem bell1_triv : trivOK 77 Bell1.circ.locs Bell1.rows = true := by
  rw [Bell1.locs_eq]; decide +kernel

theorem bell1_rows_lt : ∀ w ∈ Bell1.rows, ∀ q, w.testBit q = true → q < 77 := by
  have h : (Bell1.rows.all fun w => decide (w < 2 ^ 77)) = true := by decide +kernel
  intro w hw q hq
  have hlt := of_decide_eq_true (List.all_eq_true.mp h w hw)
  by_contra hc
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hq
  exact Bool.noConfusion hq

/-- the level-2 decoder of the Bell-pair check -/
noncomputable def D2B : Pat (concN Bell1.circ) → ℕ := dec2 Bell1.circ Bell1.rows (runDec Bell1.steps Bell1.outs)

/-- **The failure probability of the level-2 Bell-pair check is at most that of `Bad2`.** -/
theorem C2_fail_le {E : Type} [Fintype E] [DecidableEq E] (P : Finset (Loc C2) → ℝ)
    (hP : ∀ F, 0 ≤ P F) (adv : Adversary C2 E) (hadv : adv.Valid)
    (env0 : Finset (Loc C2) → E → ℂ) (henv : EnvNormalized env0) :
    failProb C2 P adv env0 D2B 0 ≤ CoverAlgebra.Pr P (Bad2 Bell1.circ) :=
  fail2_le Bell1.circ Bell1.valid Bell1.cxok bell1_prepFirst C2_valid C2_dj C2_prepFirst
    C2_measLast C2_cx Bell1.rows (detsOK_prop _ _ _ Bell1.dets) bell1_rows_lt _ 0
    Bell1.single_ok Bell1.dec_zero bell1_triv C2_steps C2_blocks C2_targets P hP adv hadv env0 henv

end L2

end Q

end FTQC
