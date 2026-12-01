/-
# Flagship Exports for Single-Block High-Rate LDPC FTQC (Stages 1–5)

Restates and checks axioms for the end-to-end machine-checked theorems proving fault-tolerant
universal Clifford+`T` computation inside a single high-rate quantum LDPC code block:
1. **Stage 2 (`BB18Memory`, `BB18Extractor`, `PlantedChecks`):**
   * `bb18Mem_tv_bound`, `bb18Mem_nonvacuous`, `bb18MemCirc_peakLive` (`≤ 36`)
   * `bb18Ext_tv_bound`, `bb18Ext_born_half`, `bb18Ext_nonvacuous`, `bb18ExtCirc_peakLive` (`≤ 36`)
2. **Stage 3 (`HGP`, `Cluster`, `PlantedStage3`):**
   * `hgp_self_rate_ge`, `hgp_distance_ge`
   * `cluster_tv_bound`, `hgpHamming58_parallel_cluster_tv_bound`
3. **Stage 4 (`Adaptive`, `WindowedCluster`):**
   * `adaptive_tv_le`, `spacetime_window_step`, `windowed_cluster_tv_le`
4. **Stage 5 (`RM15Distill`, `BB18AdaptivePBC`, `SingleCodePBC`):**
   * `rm15_distill_retry_L5`, `rm15_distill_quadratic_bound`
   * **Theorem A (`BB18AdaptivePBC`):** `bb18AdaptiveProto_causal0`, `bb18Adaptive_peakLive` (`≤ 40`),
     `bb18AdaptivePBC_ideal_cos_sq_pi_8` (`cos²(π/8) = (2 + √2)/4`),
     `bb18NonAdaptive_born_half` (`1/2`), `bb18AdaptivePBC_tv_bound` (`≤ 14745165 * p²`),
     `bb18AdaptivePBC_with_rm15_distill_bound` (`≤ 1135 * p_dist² + 14745165 * p²`),
     `bb18AdaptivePBC_nonvacuous`
   * **Theorem B (`SingleCodePBC`):** `single_code_adaptive_pbc_threshold`,
     `hgpHamming58_adaptive_pbc_threshold`
-/
import FTQC.HighRate.PauliZ4
import FTQC.HighRate.QuantumExt
import FTQC.HighRate.SymmetryDP
import FTQC.HighRate.BB18Memory
import FTQC.HighRate.BB18Extractor
import FTQC.HighRate.LDPCFamily
import FTQC.HighRate.HGP
import FTQC.HighRate.Cluster
import FTQC.HighRate.RandomOutput
import FTQC.HighRate.Adaptive
import FTQC.HighRate.WindowedCluster
import FTQC.HighRate.PlantedChecks
import FTQC.HighRate.RM15Distill
import FTQC.HighRate.PBCHelpers
import FTQC.HighRate.BB18PBCBranch0
import FTQC.HighRate.BB18PBCBranch1
import FTQC.HighRate.BB18AdaptivePBC
import FTQC.HighRate.SingleCodePBC

namespace FTQC
namespace MainHighRate

export FTQC.HR (
  bb18MemCirc_peakLive
  bb18Mem_tv_bound
  bb18Mem_nonvacuous
  bb18ExtCirc_peakLive
  bb18Ext_born_half
  bb18Ext_tv_bound
  bb18Ext_nonvacuous
  hgp_self_rate_ge
  hgp_distance_ge
  cluster_tv_bound
  hgpHamming58_parallel_cluster_tv_bound
  adaptive_tv_le
  spacetime_window_step
  windowed_cluster_tv_le
  rm15_distill_retry_L5
  rm15_distill_quadratic_bound
  bb18AdaptiveProto_causal0
  bb18AdaptiveProto_causal1
  bb18Adaptive_peakLive
  bb18AdaptivePBC_ideal_cos_sq_pi_8
  bb18NonAdaptive_born_half
  bb18AdaptivePBC_tv_bound
  bb18AdaptivePBC_with_rm15_distill_bound
  bb18AdaptivePBC_nonvacuous
  single_code_adaptive_pbc_threshold
  hgpHamming58_adaptive_pbc_threshold
)

#print axioms FTQC.MainHighRate.bb18Mem_tv_bound
#print axioms FTQC.MainHighRate.bb18Ext_tv_bound
#print axioms FTQC.MainHighRate.hgp_self_rate_ge
#print axioms FTQC.MainHighRate.hgp_distance_ge
#print axioms FTQC.MainHighRate.cluster_tv_bound
#print axioms FTQC.MainHighRate.hgpHamming58_parallel_cluster_tv_bound
#print axioms FTQC.MainHighRate.adaptive_tv_le
#print axioms FTQC.MainHighRate.spacetime_window_step
#print axioms FTQC.MainHighRate.windowed_cluster_tv_le
#print axioms FTQC.MainHighRate.rm15_distill_retry_L5
#print axioms FTQC.MainHighRate.rm15_distill_quadratic_bound
#print axioms FTQC.MainHighRate.bb18AdaptiveProto_causal0
#print axioms FTQC.MainHighRate.bb18Adaptive_peakLive
#print axioms FTQC.MainHighRate.bb18AdaptivePBC_ideal_cos_sq_pi_8
#print axioms FTQC.MainHighRate.bb18NonAdaptive_born_half
#print axioms FTQC.MainHighRate.bb18AdaptivePBC_tv_bound
#print axioms FTQC.MainHighRate.bb18AdaptivePBC_with_rm15_distill_bound
#print axioms FTQC.MainHighRate.bb18AdaptivePBC_nonvacuous
#print axioms FTQC.MainHighRate.single_code_adaptive_pbc_threshold
#print axioms FTQC.MainHighRate.hgpHamming58_adaptive_pbc_threshold

end MainHighRate
end FTQC
