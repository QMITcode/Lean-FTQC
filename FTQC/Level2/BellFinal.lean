/-
# Level 2: end-to-end fault tolerance of the concatenated Bell-pair check

`faultTolerant2`: for every finite environment, normalized environment state, admissible
adversary and local-stochastic law of weight `p`, the level-2 circuit `C2 = conc Bell1.circ` with
the decoder `D2B` returns a wrong answer with probability at most `C(N, 3) p³`, with `N` the
number of level-2 locations: any two faults are harmless (`two_good`).
-/
import FTQC.Level2.Glue16
import FTQC.Level2.BellGood

namespace FTQC

namespace Q

namespace L2

/-- no CX of `Bell1` acts on the same pair of qubits as a CX of the tick before (kernel) -/
theorem bell1_noBB : noBB Bell1.circ = true := by decide +kernel

theorem C2_facts : L2Facts Bell1.circ :=
  ⟨Bell1.valid, Bell1.cxok, bell1_prepFirst, C2_valid, C2_dj, C2_prepFirst, C2_measLast, C2_cx,
    C2_steps, C2_blocks, C2_targets⟩

/-- **Level-two end-to-end fault tolerance of the logical Bell-pair check.** -/
theorem faultTolerant2 :
    FaultTolerant C2 D2B 0 (fun p => ((C2.locs.length.choose 3 : ℕ) : ℝ) * p ^ 3) := by
  refine ⟨C2_valid, fun E _ _ env0 adv P p _ henv hadv hP => ?_⟩
  exact (C2_fail_le P hP.1 adv hadv env0 henv).trans (bad2_le Bell1.circ C2_facts bell1_noBB P p hP)

end L2

end Q

end FTQC
