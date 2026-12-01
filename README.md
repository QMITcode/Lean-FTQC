# Lean-FTQC

Machine-checked theorems about fault-tolerant quantum computing, in Lean 4 with Mathlib.

The repository holds three developments.

1. `FTQC/Quantum` is an end-to-end fault-tolerance theorem with quantum semantics. It is
   complete for one level-one construction, a logical Bell-pair check on the Steane code: one
   level, a check with a known answer (not an algorithm with random output), stochastic noise,
   and a crude bound `C(826,2) p²` that is below `p` only for `p < 2.9 × 10⁻⁶`. The
   object is the physical circuit, tick by tick, with every operation and every idle a fault
   location. The behaviour is Born-rule quantum mechanics. The noise is local-stochastic, and
   each faulty location may apply an arbitrary isometry of its qubits and an environment. The
   output is a computed answer read out by noisy measurements.
2. A two-level development is complete for its example. It bounds the logical failure
   probability of a two-level concatenated program under local-stochastic noise, with no
   unproved hypothesis about fault propagation, for one two-level program on the seven-qubit
   Steane code. It is stated in a binary error-pattern model.
   `FTQC/Level2` extends it to level two: `Q.L2.faultTolerant2` for the concatenated
   Bell-pair check (21,945 qubits, 304 ticks, about 307,000 fault locations), with the bound
   `C(N,3) p³`, `N` the number of level-two locations: any two faults are harmless. Summary in
   `FTQC/MainLevel2.lean` (not in the default target: its kernel checks take hours).
3. A skeleton holds the combinatorial and inductive lemmas of the extended-rectangle threshold
   argument, without the step that links them to circuits.

## What is proved

All statements are restated in three summary files; nothing new is proved there.

**`FTQC/MainQuantum.lean`: end-to-end fault tolerance with quantum semantics.** The statement
`Q.FaultTolerant C D ans U` is defined in `FTQC/Quantum/Defs.lean`, which holds definitions only.

- The circuit `C` is a list of ticks of |0⟩ and |+⟩ preparations, CX gates, and Z and X
  measurements. Idles are generated for every live qubit a tick does not touch.
- The fault locations are all of these operations, idles included.
- A run is a state vector of the qubits and of an arbitrary finite environment. Fresh qubits
  start in |0⟩, and |+⟩ preparation and X measurement use Hadamards. Measurements are deferred,
  which is valid because no operation acts on a measured qubit afterwards.
- The noise is a random fault set `F` drawn from any law with `Pr[G ⊆ F] ≤ p^|G|`; faults need
  not be independent. Each faulty location then applies an isometry of its own qubits and the
  environment, chosen by an adversary that knows `F`.

`C`, the decoder `D` and the answer `ans` are fault tolerant with bound `U` if, for every such
environment, adversary and law, `Pr[D(record) ≠ ans] ≤ U p`.

- `Q.Bell1.faultTolerant`: the logical Bell-pair check is fault tolerant with `U p = 340725 p²`.
  The circuit has 77 qubits, 19 ticks and 826 locations, of which 462 are idles. It prepares
  |+⟩_L and |0⟩_L of the Steane code by zero-postselection Goto preparations, applies a
  transversal logical CX, and runs one round of Steane error correction on both blocks. It then
  measures Z_L Z_L through a third block and reads X_L X_L from the X-basis readout. The answer
  is two bits, ideally `0`.
- `Q.Bell1.D_trivial`: what the decoder means. A constant decoder satisfies `FaultTolerant`
  for every valid circuit, so the content is the decoder; this hand-written theorem says that
  on trivial syndromes `D` returns the Z-readout parity of block C (Z_L Z_L) plus twice the
  X-readout parity of blocks A and B (X_L X_L).
- `Q.Bell1.nv_twoFaults`, `Q.Bell1.nv_twoFaultsXX`: two X faults on block C, or at the X readout
  of block A, make the answer wrong with positive probability under the independent law, for
  every `0 < p < 1`; they flip the Z_L Z_L and the X_L X_L bit respectively. `nv_noiseless` and
  `nv_normalized` are the other non-vacuity statements. `Q.PlantedHook.hook_refused` and
  `Q.PlantedDet.det_refused` show that the kernel checks reject a decoder without the Goto hook
  corrections, and a random readout claimed as a detector.
- The general steps, valid for any circuit:
  - `Q.shift`: a Pauli-inserted run is a signed propagated Pauli times the ideal run.
  - `Q.detector`: certified parities are deterministic.
  - `Q.localOp_lift` and `Q.runK_mem_span`: an arbitrary local operator expands in Paulis, and
    the noisy run lies in the span of Pauli-inserted runs.
  - `Q.failProb_le`: the failure probability is at most `Pr[Bad]` when all Pauli insertions on
    fault sets outside `Bad` decode correctly.
  - `Q.ft_of_checks`: level-one fault tolerance follows from three finite checks computed by
    the kernel. They are certified detector rows, a noiseless decode, and a backward
    dynamic-programming pass over every single-location Pauli.

**`FTQC/Main.lean`: the probabilistic closure theorem.** The noise is any law on sets of
faulty locations such that every set G of locations is entirely faulty with probability at
most the product of the weights of its members (`CoverAlgebra.LS`). Faults need not be
independent. Under deterministic hypotheses about what fault patterns do (the cone theorem,
the filter rule and the acceptance rule of purification trees, disjointness of sources),

- `FTQC.Main.two_level_closure`: the probability that an outer ancilla delivered to the
  program is bad, or that some outer decoding event has more than its radius of dirty columns,
  is at most an explicit number `U`;
- `FTQC.Main.steane_bound`: for programs with the event counts of the two-level Steane
  example at weight 10⁻⁶ per location, `U ≤ 5.299 × 10⁻¹³`.

**`FTQC/MainCircuit.lean`: the deterministic hypotheses, proved for one program.**
`FTQC.Main.steane_circuit_bound` assumes only the noise condition. It is stated in a
circuit-level pattern model: one finite type of physical locations holds the program, three
outer purification trees and every inner purification tree; a run is fixed by the set of
faulty locations and an adversary that chooses the Pauli error of each; X-type and Z-type
error patterns are followed block by block; decoders are syndrome decoders that are never
assumed to succeed. For every adversary and every local-stochastic noise of weight 10⁻⁶,

    Pr[ the noiselessly decoded output has an X-type logical error ] ≤ 3.450 × 10⁻¹²

`FTQC.Main.steane_circuit_Z` is the Z-type statement that holds: the Z logical value of the
output is a gauge term, a logical Z carried by the encoded |0⟩, on which it acts trivially.

**`FTQC/MainHighRate.lean`: single-block high-rate LDPC adaptive FTQC theorems.** Restates and checks standard axioms (`[propext, Classical.choice, Quot.sound]`) for Stages 1–5 in `FTQC.MainHighRate`:
- `bb18Mem_tv_bound` / `bb18Ext_tv_bound` (`n = 72` / `90`, `peakLiveQubits ≤ 36`, `(1/2, 1/2)` extractor Born output)
- `hgp_self_rate_ge` / `hgp_distance_ge` / `cluster_tv_bound` / `hgpHamming58_parallel_cluster_tv_bound` (`[[58, 16, 3]]` parallel syndrome extraction)
- `adaptive_tv_le` / `spacetime_window_step` / `windowed_cluster_tv_le` (`O(W · N_win)` windowed spacetime cluster bound)
- `rm15_distill_retry_L5` / `rm15_distill_quadratic_bound` (`[[15, 1, 3]]` Reed–Muller distillation at `≤ 1135 · p_dist²`)
- **Theorem A (`BB18AdaptivePBC`):** `bb18AdaptiveProto_causal0`, `bb18AdaptiveProto_causal1`, `bb18Adaptive_peakLive` (`≤ 40`, observed `32` on `209` qubits across `5528` / `4925` locations), `bb18AdaptivePBC_ideal_cos_sq_pi_8` (`cos²(π/8) = (2 + √2)/4` vs `bb18NonAdaptive_born_half` = `1/2`), `bb18AdaptivePBC_tv_bound` (`≤ 14745165 · p²` outside the `97`-location `< 496` block-prep mask), `bb18AdaptivePBC_with_rm15_distill_bound` (`≤ 1135 · p_dist² + 14745165 · p²`), and `bb18AdaptivePBC_nonvacuous`
- **Theorem B (`SingleCodePBC`):** `single_code_adaptive_pbc_threshold` and `hgpHamming58_adaptive_pbc_threshold`

**`FTQC/ExRec`: lemmas of the extended-rectangle argument.** These are general statements
with no particular code or gadget set in them.

- `ExRec.inTrunc_disjoint`, `ExRec.inTrunc_anti`, `ExRec.inTrunc_iff_cutOwner`: on any circuit
  graph, the truncated extended rectangles of the vertices of a set are pairwise disjoint,
  shrink when the set grows, and are exactly the parts of a partition of the circuit.
- `ExRec.bad_set_bound`: under local-stochastic noise, if every vertex of a set `T` has an
  event covered by fault sets inside its truncated rectangle, all these events occur together
  with probability at most the product of the cover weights (`ε ^ |T|` for a uniform bound).
  This uses the same noise condition and cover algebra as the closure theorem.
- `ExRec.doubly_exponential_contraction`: a monotone map of failure bounds that scales
  quadratically along a vector `u` and does not increase it sends a start below `η • u` to
  below `η ^ (2 ^ k) • u` after `k` levels.
- `ExRec.rm15_pair_third`: in the fifteen-qubit Reed-Muller code, every two-wire error has
  the syndrome of a single error on a third wire.

Not proved in `FTQC/ExRec`: that a failing extended rectangle contains a malignant fault set
in its truncated rectangle (the level-reduction step of Aliferis, Gottesman and Preskill);
any gadget, pair count or threshold value; and the hypotheses of the contraction lemma for a
concrete renormalization map. Those are checked on instances by BootLoops `ftqc_gadgets` and
`ftqc_compose renormalize`, outside Lean.

## What is not proved by the quantum development

- Concatenation. The theorem is proved for a single level, with a bound of order `p²`. A
  two-level proof needs the level-reduction step of Aliferis, Gottesman and Preskill as a
  general theorem about concatenated circuits. The level-two Bell check has 324,093 locations,
  too many for the kernel checks.
- Non-Clifford gates, and any computation whose ideal output is random. The reduction uses a
  deterministic answer.
- Noise outside the stochastic model, such as coherent noise acting at every location or
  Hamiltonian noise. Coherent noise of amplitude `ε` enters only with `p` of order `ε`.
- Density matrices and CPTP maps as such. Faults are isometries on a finite environment; CPTP
  faults follow by Stinespring dilation, which is not formalized.
- Qubit reuse. Each qubit is prepared and measured once.
- Adaptive circuits. Corrections are tracked as a Pauli frame, so the classical decoder is a
  function of the whole record.

## What is not proved by the closure development

- Anything about another program, code or noise strength.
- The link from binary error patterns to quantum states. The pattern model is the starting
  point.
- A zero-error statement in the Z sector (it is false; see `ConeDemo.gauge1`).
- Idle locations for data during an error correction and for ancillas that wait. The model
  has the location set of the tool whose example it follows (BootLoops `ftqc_compose`), so one
  model location can stand for several physical ones.
- The acceptance circuit of an outer check. Its rule (the decoded bits of the measured block
  form a trivial pattern) is a definition of the model.
- Unbounded repetition. A check has four attempts at the inner level and three at the outer
  level, and the last survivor is delivered if none accepts.
- The smaller bound 5.299 × 10⁻¹³ for the circuit model. An event that reads a block
  delivered by a retried check depends on the latest correction of every attempt, which
  enlarges its cone; the circuit-level bound counts all of them.

## Layout

| Directory | Contents |
|---|---|
| `FTQC/Cover` | covers of events by sets of locations, the filter calculus of one check, substitution, modes |
| `FTQC/Tree` | purification trees: induction, node rule, failure, the other sector, retries |
| `FTQC/Shared` | checks whose two sides share sources; the relaxed sharing (`SharedR`, `SharedTwoR`) that Steane error correction needs |
| `FTQC/Columns` | the outer level: columns, outer cones, the two-level closure theorems |
| `FTQC/Steane` | the numbers of the Steane example (`SteaneK*` with retry-enlarged cones) |
| `FTQC/Circuit` | the pattern model: codes, programs, semantics, the cone theorem at one and two levels |
| `FTQC/Factory` | the inner and outer purification trees as circuits; filter and acceptance rules proved |
| `FTQC/Assembly` | one model holding program and trees; every hypothesis discharged; the final theorem |
| `FTQC/Quantum` | quantum semantics of tick-level CSS circuits (`Defs`), Pauli propagation (`Pauli`, `Shift`), arbitrary faults (`Noise`), bitmask checkers and their soundness (`Check`, `Single`, `DP`, `Decoder`), non-vacuity tools (`NonVac`), the level-one Bell-pair check (`Bell1*`), planted defects (`Planted`) |
| `FTQC/HighRate` | `ZMod 4` Clifford+`prepT` extension (`PauliZ4`), extended gate set & phase tracking (`QuantumExt`), Born-rule total-variation bound (`RandomOutput`), Proposition 7.1 circuit-distance & $t=1$ backward DP & orbit-refutation CSS distance certificates (`DistanceCert`), `SynBST` / coset-collapsed $t=1$ backward DP / Born symmetry / packed `BTree` kernel checkers (`SymmetryDP`), kernel-certified BB18/BB54/BB72 codes (`BBCodes`), flagged BB18 memory (`BB18Memory`), addressable BB18 `(1/2, 1/2)` extractor (`BB18Extractor`), LDPC & CSS rate bounds (`LDPCFamily`), hypergraph-product codes `[[58, 16, 3]]` & constant-rate families (`HGP`), fault-graph animal counting, cluster decomposition, threshold TV bound & edge-colored parallel syndrome extraction (`Cluster`), causal mid-circuit adaptive semantics & no-`2^W` marginalization (`Adaptive`), overlapping windowed spacetime check & `O(W * N_win)` cluster TV bound (`WindowedCluster`), planted-defect checks P1–P4 (`PlantedChecks`), `[[15, 1, 3]]` magic-state distillation retries (`RM15Distill`), packed PBC helpers & fast bad-pair checkers (`PBCHelpers`, `PBCFastCheck`), sharded Branch 0 & Branch 1 adaptive PBC kernel certificates (`BB18PBCBranch0*`, `BB18PBCBranch1*`), end-to-end single-block BB18 adaptive Clifford+`T` theorem (`BB18AdaptivePBC`), general constant-rate LDPC + distillation threshold theorem (`SingleCodePBC`), flagship export summary (`MainHighRate`) |
| `FTQC/ExRec` | truncated extended rectangles, factorization of local-stochastic noise over them, the contraction induction, a Reed-Muller check |
| `FTQC/Check` | sanity lemmas, non-vacuity instances, and an audit that fault sets exist which cause the bounded event |
| `scripts` | exact rational computations whose results are restated and re-proved in `FTQC/Steane` |

All declarations are in the namespace `FTQC`.

## Build

Lean `v4.30.0` and Mathlib `v4.30.0` (pinned in `lean-toolchain` and `lake-manifest.json`).

```sh
lake exe cache get   # prebuilt Mathlib
lake build
```

The build prints the axioms of the main theorems. Every one depends on at most `propext`,
`Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no added axiom and no
`native_decide`; some finite checks use `decide +kernel`. Once Mathlib is in place, building the
99 modules takes about twelve minutes on a 12-thread machine. The kernel checks of the Bell-pair
check alone take about five minutes: the single-fault pass about 210 s, the detector
certificates about 75 s, and validity 13 s.

The data of the Bell-pair check (`FTQC/Quantum/Bell1Data.lean`) is generated by a script in
the research repository. Nothing in it is trusted: every property used is checked by the
kernel.

## License

MIT. See `LICENSE`.
