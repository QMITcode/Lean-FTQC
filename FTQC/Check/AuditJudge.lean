/-
Axiom audit for `FTQC.Judge.ComposedZonesSoundness`: confirms 0 `sorry` and standard axioms only.
-/
import FTQC.Judge.ComposedZonesSoundness

namespace FTQC

namespace AuditJudge

#print axioms FTQC.JudgeSoundness.composed_zones_union_soundness
#print axioms FTQC.JudgeSoundness.composed_zones_union_soundness_clamped
#print axioms FTQC.JudgeSoundness.knill_endpoint_closed_partition_soundness
#print axioms FTQC.JudgeSoundness.placed_factory_retry_exhaustion_soundness
#print axioms FTQC.JudgeSoundness.window_floor_monotonicity
#print axioms FTQC.JudgeSoundness.placed_factory_stage2_bayes_soundness
#print axioms FTQC.JudgeSoundness.placed_factory_T1_exact

#print axioms FTQC.JudgeSoundness.knill_endpoint_closed_partition_multi_epoch_soundness
#print axioms FTQC.JudgeSoundness.placed_factory_retry_exhaustion_coin_LS_soundness
#print axioms FTQC.JudgeSoundness.placed_factory_stage2_bayes_LS_soundness
#print axioms FTQC.JudgeSoundness.placed_factory_T1_LS_exact

end AuditJudge

end FTQC
