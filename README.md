# Lean-FTQC

Machine-checked theorems about fault-tolerant quantum computing, in Lean 4 with Mathlib.

The repository holds two developments. The first is complete for its example: a bound on the
logical failure probability of a two-level concatenated program under local-stochastic noise,
and its evaluation, with no unproved hypothesis about fault propagation, for one two-level
program on the seven-qubit Steane code. The second is a skeleton: the combinatorial and
inductive lemmas of the extended-rectangle threshold argument, without the step that links
them to circuits.

## What is proved

All statements are restated in two summary files; nothing new is proved there.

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
`native_decide`; some finite checks use `decide +kernel`. Building the 79 modules takes about
five minutes on a 12-thread machine once Mathlib is in place.

## License

MIT. See `LICENSE`.
