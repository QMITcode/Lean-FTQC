/-
# Summary of the Lean development (stages 1-8)

This file imports the final development and restates the results a reader should look at.
Every statement below is a restatement (`theorem ... := original`) or a `#check` of a
theorem proved in the imported files; nothing new is proved here.

Conventions used throughout. `S` is a finite set of physical fault locations ("sources")
with weights `w s ≥ 0`. A fault pattern is a set `F ⊆ S`; an event is a set of fault
patterns. A family `GG` of subsets of `S` COVERS an event `E` if every `F ∈ E` contains some
`G ∈ GG`; its weight is `Σ_{G∈GG} Π_{s∈G} w s`. A law `P` on fault patterns is
LOCAL-STOCHASTIC with weights `w` (`LS P w`) if `Pr[G ⊆ F] ≤ Π_{s∈G} w s` for every `G ⊆ S`.

ONLY ONE HYPOTHESIS IN THE WHOLE DEVELOPMENT IS PROBABILISTIC: `LS P w` (together with
`P ≥ 0`). It is used once, in L1, to turn a cover into a probability bound. Every other
hypothesis (contracts, cone inclusions, disjointness of regions, acceptance rules, `ρ < 1`)
is a deterministic statement about sets of sources and sets of fault patterns.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeNode
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTreeG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Check.NonVacuity7
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance2

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Main

open CoverAlgebra FilterCalculus Stage3 Shared Closure Columns

/-! ## 1. Cover algebra (stage 1) -/

/-- **L1 (cover bound; the only use of the noise hypothesis).** If the event `E` is covered by
the family `GG`, then for every local-stochastic law, `Pr[E] ≤ weight(GG)`.
Probabilistic hypotheses: `P ≥ 0` and `LS P w`. -/
theorem cover_bound {S : Type*} [DecidableEq S] [Fintype S] {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) {E GG : Finset (Finset S)} (hc : Covered E GG) :
    Pr P E ≤ weight w GG :=
  L1_cover_bound hP hLS hc

/-- **L2 (union).** Covers of two events give a cover of their union whose weight is at most
the sum of the weights. Deterministic. -/
theorem cover_union {S : Type*} [DecidableEq S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {E1 E2 GG1 GG2 : Finset (Finset S)} (h1 : Covered E1 GG1) (h2 : Covered E2 GG2) :
    Covered (E1 ∪ E2) (GG1 ∪ GG2) ∧ weight w (GG1 ∪ GG2) ≤ weight w GG1 + weight w GG2 :=
  ⟨L2_cover_union h1 h2, L2_weight_union hw GG1 GG2⟩

/-- **L3 (product on disjoint sources).** If `E1` is covered inside `A` and `E2` inside `B`,
with `A ∩ B = ∅`, then `Pr[E1 ∩ E2] ≤ weight(GG1) · weight(GG2)`. The disjointness of the
supports is deterministic; the probabilistic hypotheses are `P ≥ 0` and `LS P w`. -/
theorem cover_product {S : Type*} [DecidableEq S] [Fintype S] {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) {E1 E2 GG1 GG2 : Finset (Finset S)} {A B : Finset S}
    (h1 : Covered E1 GG1) (h2 : Covered E2 GG2)
    (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) (hAB : Disjoint A B) :
    Pr P (E1 ∩ E2) ≤ weight w GG1 * weight w GG2 :=
  L3 hP hLS h1 h2 hA hB hAB

/-! ## 2. The first accepted attempt (stage 1, L5) -/

/-- **L5 (first accepted attempt).** Attempt `k < K` is rejected on `R k` and has the event
`Ev k`. If the rejection of every attempt is covered with weight `≤ ρ < 1`, the event of every
attempt with weight `≤ c`, all inside the attempt's own sources, and different attempts use
disjoint sources, then "some attempt `k` is the first not rejected one and has `Ev k`" has
probability `≤ c Σ_{j<K} ρ^j ≤ c/(1-ρ)`. Deterministic hypotheses: the covers, supports,
disjointness of attempts, `0 ≤ ρ < 1`, `c ≥ 0`; probabilistic: `P ≥ 0`, `LS P w`. -/
theorem first_accepted {S : Type*} [DecidableEq S] [Fintype S] {P : Finset S → ℝ}
    {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {R Ev RR EE : ℕ → Finset (Finset S)} {A : ℕ → Finset S} {rho c : ℝ} (K : ℕ)
    (hRc : ∀ k < K, Covered (R k) (RR k)) (hEc : ∀ k < K, Covered (Ev k) (EE k))
    (hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k) (hEsub : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k)
    (hdis : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (hR : ∀ k < K, weight w (RR k) ≤ rho) (hE : ∀ k < K, weight w (EE k) ≤ c)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hc0 : 0 ≤ c) :
    Pr P (firstAccept R Ev K) ≤ c / (1 - rho) :=
  (L5 hP hLS hw K hRc hEc hRsub hEsub hdis hR hE hrho0 hrho1 hc0).2

/-! ## 3. One check with disjoint sources (stage 2, thm:filter)

`FilterCalculus.M2` (junk of the output) and `FilterCalculus.M3` (dirt of the output): for
one attempt of a check whose survivor `A`, partner `B` and step use pairwise disjoint source
sets (`CheckData.Valid`, deterministic: covers of `J_A`, `J_B`, of the moment events of
`D_A`, `D_B`, of the step dirt `M` and fresh dirt `f`, each inside its own sources), the
filter rule's output junk `J'` has a cover with weight
`π_A π_B + Σ_{|A0| = w_min} Σ_{A2 ⊆ A0} μ_A'(A2) μ_Y(A0 \ A2)` and, for every `A0`,
"not `J'` and `A0 ⊆ D'`" has a cover with weight
`Σ_{A1 ⊆ A0} q_g^{|A0 \ A1|} inh'(A1)`, `inh = μ_A μ_Y + π_B μ_A + π_A μ_Y`. The probability
forms use `LS P w` only. -/

#check @FilterCalculus.M2
#check @FilterCalculus.M3

/-! ## 4. One check with SHARED sources (stages 4 and 7)

`Shared.one_attempt`: one attempt in which the partner-side step dirt may share sources with
the survivor's latest step at the same coordinate (`ShData.Valid`, deterministic). It gives
the junk, the dirt and the joint (inherited, fresh) output covers.

`Shared.check_contractG` (stage 7, R1 + R2): `K` attempts with joint (old, last) contracts
for survivor and partner. Deterministic hypotheses: the joint input contracts; the step dirt
`M` on `A` covered inside `St0 ∪ L(A)` with weight `≤ gm A`; the fresh dirt on `A` covered
inside `F(A)` with weight `≤ gf A`; the REJECTING step events covered inside `St0 ∪ L(C)`
(the survivor's latest-step sources at any coordinates: R1) with weight `≤ ρ_step`; the
acceptance rule "rejected only if a flag, a dirty coordinate, or a rejecting step event";
`StepDisj` within an attempt; disjoint attempts; nonnegative numbers and moment functions;
`ρ = π_A + π_B + Σ_c μ̄_A{c} + Σ_c μ̄_B{c} + ρ_step < 1`. Conclusion: the delivered block
has a joint contract of the same shape on `T' = ⋃_k oldR_k` with latest-step sources
`L'_c = ⋃_k F_{k,c}`, junk weight `junkG/(1-ρ) + ρ^K`, joint moment `jointG/(1-ρ)`. The rates
are moment functions (R2); per-column rates are `colRate q`, stage 4's rates `powRate q`.
`Shared.check_contract2R` is R1 alone with stage 4's numbers. -/

#check @Shared.one_attempt
#check @Shared.check_contractG
#check @Shared.check_contract2R
#check @Shared.other_retryG

/-! ## 5. Tree theorems

* `Stage3.tree_contract_node_addr` (stage 5): per-node disjoint-source purification trees;
  every root block has a plain contract with the recursive numbers `numsN`, the region
  hypotheses derived from "distinct addresses have disjoint sources".
* `Shared.tree_contract_sharedG` (stage 7): one-sector shared-source tree, R1 + R2.
* `Shared.tree_contract_two_addrG` (stage 7): two-sector shared-source tree with per-node
  parameters and moment-function rates, rejecting events allowed in `St0 ∪` (survivor's
  latest step), region hypotheses from addresses. Both sectors of the root block have joint
  contracts with the numbers `numsTG`.
* `Columns.outer_tree_physG` (stage 7): the same tree at the physical level, with its leaf and
  step contracts DERIVED from inner decoding events (cone inclusions, column moments,
  rejecting cones in `St0 ∪` survivor's latest step). All hypotheses deterministic. -/

#check @Stage3.tree_contract_node_addr
#check @Shared.tree_contract_sharedG
#check @Shared.tree_contract_two_addrG
#check @Columns.outer_tree_physG

/-! ## 6. The two-level closure theorem (stages 6 and 7)

`Columns.TwoLevelC.closure_cover` / `closure_pr` (stage 6): the generic form, with plain
contracts for inner ancillas and local (old, latest-step) contracts for outer ancillas. -/

#check @Columns.TwoLevelC.closure_cover
#check @Columns.TwoLevelC.closure_pr

/-- **The two-level closure theorem, tree form, probability form (stage 7: R1 + R2).**
For a two-level program `X` (one Pauli sector) whose inner ancillas are root blocks of
per-node disjoint-source purification trees and whose outer ancillas are root blocks of
physical-level shared-source two-sector trees built from inner decoding events, the final
event (a delivered outer ancilla is junk, or an outer decoding event exceeds its radius) has
probability at most `U`, where `U = Σ_{b delivered} π₂(b) + Σ_o Σ_{|A| = t₂+1}` (union
moment of the program's column moments and the consumed outer ancillas' moments).
Every field of `TreeHypG` is DETERMINISTIC (addresses, admissibility `ρ < 1`, leaf and step
contracts of the inner trees, cone and column inclusions and disjointness, (D1) at both
levels, the R1 rejection-cone condition, the R2 column-moment bounds). The only
probabilistic hypotheses are `P ≥ 0` and `LS P w`. -/
theorem two_level_closure {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S]
    [DecidableEq I] [Fintype I] [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2]
    [Fintype Ω] (X : TwoLevelC S I Cc ι Q1 Q2 Ω) (w : S → ℝ)
    {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OCone S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHypG w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ X.U w :=
  (TwoLevelC.closure_treesCG hT).2 hP hLS

/-- The cover form of the same theorem (no probability at all): `Final` is covered by sets of
physical sources of total weight `≤ U`. -/
theorem two_level_closure_cover {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S]
    [DecidableEq I] [Fintype I] [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2]
    [Fintype Ω] (X : TwoLevelC S I Cc ι Q1 Q2 Ω) (w : S → ℝ)
    {tA : Q1 → NTree I} {phA : Q1 → Phys S I} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OCone S ι Cc} {sB : Q2 → Bool}
    (hT : X.TreeHypG w tA phA sA tB oc sB) :
    ∃ GG : Finset (Finset S), Covered X.Final GG ∧ weight w GG ≤ X.U w :=
  (TwoLevelC.closure_treesCG hT).1

/-- Two Pauli sectors (L2): the same trees and cone data, sector `s` read from every ancilla;
`Pr[Final(false) ∪ Final(true)] ≤ U(false) + U(true)`. -/
theorem two_level_closure_two_sectors {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S]
    [DecidableEq I] [Fintype I] [DecidableEq Cc] [Fintype Cc] [DecidableEq Q1] [DecidableEq Q2]
    [Fintype Ω] {w : S → ℝ} {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (X : Bool → TwoLevelC S I Cc ι Q1 Q2 Ω) {tA : Q1 → NTree I} {phA : Q1 → Phys S I}
    {tB : Q2 → TTreeG Cc} {oc : Q2 → OCone S ι Cc}
    (hT : ∀ s, (X s).TreeHypG w tA phA (fun _ => s) tB oc (fun _ => s)) :
    Pr P ((X false).Final ∪ (X true).Final) ≤ (X false).U w + (X true).U w :=
  two_sector_treesG hP hLS X hT

/-! ## 7. Non-vacuity (stage 7, R3)

`NV7.instance7`: an instance of `two_level_closure` with an outer tree that has a check node
(`K = 2`), a partner measurement event that shares a physical source with the survivor's
latest-step event at the same column and is also the rejecting event, and one inner ancilla;
`U = 841/10000` exactly (`NV7.U_eval7`), against the exact probability
`≈ 3.978e-2` for independent faults of probability `1/100` (`nv7.py`). -/

#check @NV7.instance7
#check @NV7.U_eval7
#check @NV7.features7

/-! ## 8. A number for a two-level Steane program (stage 8)

`CardForms.lean`: when every moment function depends only on the number of coordinates, the
sums over sets of coordinates in `numsN`, `numsTG`, `coneW` and `progW` are binomial sums
(`rep_numsN`, `rep_numsTG`, `coneW_eq`, `progW_eq`; equalities with a rational mirror).

`SteaneInstance2.lean`: one program `X` with seven inner coordinates, seven columns,
`t₁ = t₂ = 1`, four outer events (two per sector) and every source of weight `10⁻⁶`. An index
of `Q1` or `Q2` is a READING: an ancilla together with the sector in which an event reads it.
`Skeleton1` lists the counts taken from the BootLoops example `closure-two-level-steane.json`
(locations per coordinate and consumed ancillas of every inner event, inner events of every
column, consumed and delivered outer ancillas, the four purification trees with `K = 4` inner
and `K = 3` outer attempts). For every such program that satisfies `TreeHypG`,
`U = Uq` exactly (`steane_U_eq1`; `Uq` is a rational with about 4500 digits, equal to the value
of `steane_inst.py`, `Uq_val`) and `Pr[Final] ≤ 5299/10^16`. -/

#check @Steane.steane_U_eq1
#check @Steane.Uq_le
#check @Steane.Uq_ge

/-- **The Steane instance.** Any program with the skeleton of the example that satisfies the
deterministic hypotheses `TreeHypG` fails with probability at most `5.299 × 10⁻¹³` under
local-stochastic noise of weight `10⁻⁶`. -/
theorem steane_bound {S ι Q1 Q2 : Type*} [DecidableEq S] [Fintype S] [DecidableEq Q1]
    [DecidableEq Q2] {X : TwoLevelC S (Fin 7) (Fin 7) ι Q1 Q2 (Fin 4)} {w : S → ℝ}
    {tA : Q1 → NTree (Fin 7)} {phA : Q1 → Phys S (Fin 7)} {sA : Q1 → Bool}
    {tB : Q2 → TTreeG (Fin 7)} {oc : Q2 → OCone S ι (Fin 7)} {sB : Q2 → Bool}
    (hS : Steane.Skeleton1 X w tA sA tB sB) (hT : X.TreeHypG w tA phA sA tB oc sB)
    {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) :
    Pr P X.Final ≤ 5299 / 10 ^ 16 :=
  Steane.steane_two_level_one hS hT hP hLS

end Main

#print axioms Main.steane_bound
#print axioms Main.cover_bound
#print axioms Main.first_accepted
#print axioms Main.two_level_closure
#print axioms Main.two_level_closure_cover
#print axioms Main.two_level_closure_two_sectors
#print axioms Shared.check_contractG
#print axioms Shared.tree_contract_two_addrG
#print axioms Columns.outer_tree_physG
#print axioms NV7.instance7

end FTQC
