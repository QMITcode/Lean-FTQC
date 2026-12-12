/-
Stage 2: the local-stochastic filter calculus for ONE ATTEMPT of ONE CHECK, and one
retry level, built on CoverAlgebra (stage 1, unchanged).

M4 tail over coordinates            (Corollary cor:tail)
M1 union of two processes           (Lemma lem:modes (i), for the partner side Y = D_B ∪ M)
M2 junk flag of the checked sector  (Theorem thm:filter, "Junk")
M3 dirt of the checked sector       (Theorem thm:filter, "Dirt")
M5 one retry level                  (Theorem thm:filter, "Retries"; Lemma lem:retry)
-/
import Mathlib
import FTQC.Cover.CoverAlgebra

namespace FTQC

open Finset

namespace FilterCalculus

open CoverAlgebra

variable {S : Type*} [DecidableEq S]

/-! ### Generic tools on covers and families -/

omit [DecidableEq S] in
lemma covered_mono {E E' GG : Finset (Finset S)} (h : E ⊆ E') (hc : Covered E' GG) :
    Covered E GG :=
  fun F hF => hc F (h hF)

omit [DecidableEq S] in
lemma covered_singleton_empty (E : Finset (Finset S)) : Covered E {∅} :=
  fun _ _ => ⟨∅, Finset.mem_singleton_self _, Finset.empty_subset _⟩

omit [DecidableEq S] in
lemma weight_singleton_empty (w : S → ℝ) : weight w ({∅} : Finset (Finset S)) = 1 := by
  simp [weight, wpow]

/-- A union bound over an index set: cover part. -/
lemma covered_biUnion {ι : Type*} {E : Finset (Finset S)} {I : Finset ι}
    {Ev GG : ι → Finset (Finset S)}
    (hE : ∀ F ∈ E, ∃ i ∈ I, F ∈ Ev i) (hc : ∀ i ∈ I, Covered (Ev i) (GG i)) :
    Covered E (I.biUnion GG) := by
  intro F hF
  obtain ⟨i, hi, hFi⟩ := hE F hF
  obtain ⟨G, hG, hGF⟩ := hc i hi F hFi
  exact ⟨G, Finset.mem_biUnion.mpr ⟨i, hi, hG⟩, hGF⟩

/-- A union bound over an index set: weight part (iterated L2). -/
lemma weight_biUnion_le {ι : Type*} {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (I : Finset ι)
    (GG : ι → Finset (Finset S)) :
    weight w (I.biUnion GG) ≤ ∑ i ∈ I, weight w (GG i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (L2_weight_union hw _ _).trans (add_le_add le_rfl ih)

lemma pairFam_subset {GG1 GG2 : Finset (Finset S)} {A B : Finset S}
    (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) :
    ∀ G ∈ pairFam GG1 GG2, G ⊆ A ∪ B := by
  intro G hG
  obtain ⟨G1, h1, G2, h2, rfl⟩ := mem_pairFam.mp hG
  exact Finset.union_subset_union (hA G1 h1) (hB G2 h2)

/-- L3 with upper bounds on the two factors (needs `w ≥ 0` to multiply inequalities). -/
lemma weight_pairFam_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {GG1 GG2 : Finset (Finset S)}
    {A B : Finset S} (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) (hAB : Disjoint A B)
    {a b : ℝ} (h1 : weight w GG1 ≤ a) (h2 : weight w GG2 ≤ b) :
    weight w (pairFam GG1 GG2) ≤ a * b := by
  rw [L3_weight_eq hA hB hAB]
  exact mul_le_mul h1 h2 (weight_nonneg hw _) ((weight_nonneg hw _).trans h1)

/-! ### M4: tail over coordinates (Corollary cor:tail) -/

section Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]

/-- The event "more than `t` of the `B i` hold". -/
def tailEv (B : ι → Finset (Finset S)) (t : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => t < (univ.filter (fun i => F ∈ B i)).card)

/-- The event "all `B i`, `i ∈ A`, hold". -/
def allEv (B : ι → Finset (Finset S)) (A : Finset ι) : Finset (Finset S) :=
  univ.filter (fun F => ∀ i ∈ A, F ∈ B i)

theorem M4_covered (B : ι → Finset (Finset S)) (GG : Finset ι → Finset (Finset S)) (t : ℕ)
    (hc : ∀ A : Finset ι, A.card = t + 1 → Covered (allEv B A) (GG A)) :
    Covered (tailEv B t) ((powersetCard (t + 1) univ).biUnion GG) := by
  refine covered_biUnion (Ev := allEv B) ?_ ?_
  · intro F hF
    have h : t < (univ.filter (fun i => F ∈ B i)).card := (Finset.mem_filter.mp hF).2
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp (hA hi)).2⟩
  · intro A hA
    exact hc A (Finset.mem_powersetCard.mp hA).2

omit [DecidableEq ι] [Fintype S] in
theorem M4_weight_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (GG : Finset ι → Finset (Finset S))
    (W : Finset ι → ℝ) (t : ℕ) (hW : ∀ A : Finset ι, A.card = t + 1 → weight w (GG A) ≤ W A) :
    weight w ((powersetCard (t + 1) univ).biUnion GG)
      ≤ ∑ A ∈ powersetCard (t + 1) (univ : Finset ι), W A :=
  (weight_biUnion_le hw _ _).trans
    (Finset.sum_le_sum fun A hA => hW A (Finset.mem_powersetCard.mp hA).2)

/-- M4, full statement: `Pr[N > t] ≤ ∑_{|A| = t+1} W A`. -/
theorem M4 {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (B : ι → Finset (Finset S)) (GG : Finset ι → Finset (Finset S))
    (W : Finset ι → ℝ) (t : ℕ)
    (hc : ∀ A : Finset ι, A.card = t + 1 → Covered (allEv B A) (GG A))
    (hW : ∀ A : Finset ι, A.card = t + 1 → weight w (GG A) ≤ W A) :
    Pr P (tailEv B t) ≤ ∑ A ∈ powersetCard (t + 1) (univ : Finset ι), W A :=
  (L1_cover_bound hP hLS (M4_covered B GG t hc)).trans (M4_weight_le hw GG W t hW)

end Tail

/-! ### Coordinates, moment events, the primed convention, splitting -/

variable {C : Type*} [DecidableEq C]

/-- The event "not `N`, and every coordinate of `A` is in `D`". With `N = ∅` this is the
plain requirement "`A ⊆ D`". -/
def momEv [Fintype S] (N : Finset (Finset S)) (D : C → Finset (Finset S)) (A : Finset C) :
    Finset (Finset S) :=
  univ.filter (fun F => F ∉ N ∧ ∀ c ∈ A, F ∈ D c)

omit [DecidableEq C] in
lemma mem_momEv [Fintype S] {N : Finset (Finset S)} {D : C → Finset (Finset S)}
    {A : Finset C} {F : Finset S} :
    F ∈ momEv N D A ↔ F ∉ N ∧ ∀ c ∈ A, F ∈ D c := by
  unfold momEv
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Primed convention for families: the empty requirement is covered by `{∅}`. -/
def primeFam (E : Finset C → Finset (Finset S)) (A : Finset C) : Finset (Finset S) :=
  if A = ∅ then {∅} else E A

/-- Primed convention for moments: `μ'(∅) = 1`. -/
def prime (mu : Finset C → ℝ) (A : Finset C) : ℝ := if A = ∅ then 1 else mu A

omit [DecidableEq S] in
lemma prime_covered {X E : Finset C → Finset (Finset S)}
    (h : ∀ A, A.Nonempty → Covered (X A) (E A)) (A : Finset C) :
    Covered (X A) (primeFam E A) := by
  unfold primeFam
  split_ifs with h0
  · exact covered_singleton_empty _
  · exact h A (Finset.nonempty_iff_ne_empty.mpr h0)

omit [DecidableEq S] in
lemma prime_subset {E : Finset C → Finset (Finset S)} {T : Finset C → Finset S}
    (h : ∀ A, A.Nonempty → ∀ G ∈ E A, G ⊆ T A) (A : Finset C) :
    ∀ G ∈ primeFam E A, G ⊆ T A := by
  unfold primeFam
  split_ifs with h0
  · intro G hG
    rw [Finset.mem_singleton.mp hG]
    exact Finset.empty_subset _
  · exact h A (Finset.nonempty_iff_ne_empty.mpr h0)

omit [DecidableEq S] in
lemma prime_weight {w : S → ℝ} {E : Finset C → Finset (Finset S)} {mu : Finset C → ℝ}
    (h : ∀ A, A.Nonempty → weight w (E A) ≤ mu A) (A : Finset C) :
    weight w (primeFam E A) ≤ prime mu A := by
  unfold primeFam prime
  split_ifs with h0
  · exact (weight_singleton_empty w).le
  · exact h A (Finset.nonempty_iff_ne_empty.mpr h0)

omit [DecidableEq S] in
lemma prime_weight_pow {w : S → ℝ} {E : Finset C → Finset (Finset S)} {q : ℝ}
    (h : ∀ A, A.Nonempty → weight w (E A) ≤ q ^ A.card) (A : Finset C) :
    weight w (primeFam E A) ≤ q ^ A.card := by
  unfold primeFam
  split_ifs with h0
  · rw [h0, weight_singleton_empty]
    simp
  · exact h A (Finset.nonempty_iff_ne_empty.mpr h0)

/-- If every coordinate of `A` satisfies `P` or `Q`, then `A` splits into a part satisfying
`P` and a complementary part satisfying `Q`. -/
lemma exists_split {A : Finset C} {P Q : C → Prop} (h : ∀ c ∈ A, P c ∨ Q c) :
    ∃ A' ∈ A.powerset, (∀ c ∈ A', P c) ∧ ∀ c ∈ A \ A', Q c := by
  classical
  refine ⟨A.filter P, Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    fun c hc => (Finset.mem_filter.mp hc).2, fun c hc => ?_⟩
  obtain ⟨hcA, hn⟩ := Finset.mem_sdiff.mp hc
  rcases h c hcA with hp | hq
  · exact absurd (Finset.mem_filter.mpr ⟨hcA, hp⟩) hn
  · exact hq

/-- Family for "some split `A = A' ⊔ (A \ A')`, first requirement on `A'`, second on the
rest": union over `A' ⊆ A` of the pair families. -/
def splitFam (E1 E2 : Finset C → Finset (Finset S)) (A : Finset C) : Finset (Finset S) :=
  A.powerset.biUnion (fun A' => pairFam (E1 A') (E2 (A \ A')))

lemma splitFam_covered {T : Finset (Finset S)} {A : Finset C}
    {X1 X2 E1 E2 : Finset C → Finset (Finset S)}
    (hsplit : ∀ F ∈ T, ∃ A' ∈ A.powerset, F ∈ X1 A' ∧ F ∈ X2 (A \ A'))
    (h1 : ∀ A', Covered (X1 A') (E1 A')) (h2 : ∀ A', Covered (X2 A') (E2 A')) :
    Covered T (splitFam E1 E2 A) := by
  unfold splitFam
  refine covered_biUnion (Ev := fun A' => X1 A' ∩ X2 (A \ A')) ?_ ?_
  · intro F hF
    obtain ⟨A', hA', h⟩ := hsplit F hF
    exact ⟨A', hA', Finset.mem_inter.mpr h⟩
  · intro A' _
    exact cover_inter (h1 A') (h2 (A \ A'))

/-- Convolution bound for a split family: this is where "requirements on different
coordinates use disjoint sources" (`hd`) is used. -/
lemma splitFam_weight_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {A : Finset C}
    {E1 E2 : Finset C → Finset (Finset S)} {T1 T2 : Finset C → Finset S}
    {m1 m2 : Finset C → ℝ}
    (hs1 : ∀ A', ∀ G ∈ E1 A', G ⊆ T1 A') (hs2 : ∀ A', ∀ G ∈ E2 A', G ⊆ T2 A')
    (hd : ∀ A' ∈ A.powerset, Disjoint (T1 A') (T2 (A \ A')))
    (hm1 : ∀ A', weight w (E1 A') ≤ m1 A') (hm2 : ∀ A', weight w (E2 A') ≤ m2 A') :
    weight w (splitFam E1 E2 A) ≤ ∑ A' ∈ A.powerset, m1 A' * m2 (A \ A') := by
  unfold splitFam
  refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun A' hA' => ?_)
  exact weight_pairFam_le hw (hs1 A') (hs2 _) (hd A' hA') (hm1 A') (hm2 _)

lemma splitFam_subset {A : Finset C} {E1 E2 : Finset C → Finset (Finset S)} {U : Finset S}
    (h1 : ∀ A' ∈ A.powerset, ∀ G ∈ E1 A', G ⊆ U)
    (h2 : ∀ A' ∈ A.powerset, ∀ G ∈ E2 (A \ A'), G ⊆ U) :
    ∀ G ∈ splitFam E1 E2 A, G ⊆ U := by
  intro G hG
  obtain ⟨A', hA', hG'⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨G1, g1, G2, g2, rfl⟩ := mem_pairFam.mp hG'
  exact Finset.union_subset (h1 A' hA' G1 g1) (h2 A' hA' G2 g2)

/-! ### One attempt of one check: data and hypotheses -/

/-- All the data of one attempt of one check (checked sector). -/
structure CheckData (S : Type*) (C : Type*) where
  /-- sources of the survivor subtree, of the partner subtree, of the step -/
  SA : Finset S
  SB : Finset S
  St : Finset S
  /-- step sources attached to coordinate `c` (locality) -/
  Src : C → Finset S
  /-- junk flags -/
  JA : Finset (Finset S)
  JB : Finset (Finset S)
  /-- `c` dirty in A, in B; step dirt on the partner side at `c`; fresh dirt at `c` -/
  DA : C → Finset (Finset S)
  DB : C → Finset (Finset S)
  Mc : C → Finset (Finset S)
  f : C → Finset (Finset S)
  /-- covering families of the junk flags -/
  EJA : Finset (Finset S)
  EJB : Finset (Finset S)
  /-- covering families of the moment events -/
  EA : Finset C → Finset (Finset S)
  EB : Finset C → Finset (Finset S)
  EM : Finset C → Finset (Finset S)
  Ef : Finset C → Finset (Finset S)
  /-- contract numbers -/
  piA : ℝ
  piB : ℝ
  qm : ℝ
  qg : ℝ
  muA : Finset C → ℝ
  muB : Finset C → ℝ

/-- The hypotheses: disjointness of the three source sets, locality of the step, the two
input contracts and the step contract. -/
structure CheckData.Valid [Fintype S] (d : CheckData S C) (w : S → ℝ) : Prop where
  disjAB : Disjoint d.SA d.SB
  disjAt : Disjoint d.SA d.St
  disjBt : Disjoint d.SB d.St
  src_sub : ∀ c, d.Src c ⊆ d.St
  src_disj : ∀ c c', c ≠ c' → Disjoint (d.Src c) (d.Src c')
  JA_cov : Covered d.JA d.EJA
  JA_sub : ∀ G ∈ d.EJA, G ⊆ d.SA
  JA_wt : weight w d.EJA ≤ d.piA
  JB_cov : Covered d.JB d.EJB
  JB_sub : ∀ G ∈ d.EJB, G ⊆ d.SB
  JB_wt : weight w d.EJB ≤ d.piB
  DA_cov : ∀ A, A.Nonempty → Covered (momEv d.JA d.DA A) (d.EA A)
  DA_sub : ∀ A, A.Nonempty → ∀ G ∈ d.EA A, G ⊆ d.SA
  DA_wt : ∀ A, A.Nonempty → weight w (d.EA A) ≤ d.muA A
  DB_cov : ∀ A, A.Nonempty → Covered (momEv d.JB d.DB A) (d.EB A)
  DB_sub : ∀ A, A.Nonempty → ∀ G ∈ d.EB A, G ⊆ d.SB
  DB_wt : ∀ A, A.Nonempty → weight w (d.EB A) ≤ d.muB A
  M_cov : ∀ A, A.Nonempty → Covered (momEv ∅ d.Mc A) (d.EM A)
  M_sub : ∀ A, A.Nonempty → ∀ G ∈ d.EM A, G ⊆ A.biUnion d.Src
  M_wt : ∀ A, A.Nonempty → weight w (d.EM A) ≤ d.qm ^ A.card
  f_cov : ∀ A, A.Nonempty → Covered (momEv ∅ d.f A) (d.Ef A)
  f_sub : ∀ A, A.Nonempty → ∀ G ∈ d.Ef A, G ⊆ A.biUnion d.Src
  f_wt : ∀ A, A.Nonempty → weight w (d.Ef A) ≤ d.qg ^ A.card

namespace CheckData

/-- all sources of the attempt -/
def Att (d : CheckData S C) : Finset S := d.SA ∪ d.SB ∪ d.St

/-- partner side of the comparison: `Y c := DB c ∪ Mc c` -/
def Y (d : CheckData S C) (c : C) : Finset (Finset S) := d.DB c ∪ d.Mc c

/-- family for "not `JB` and `A ⊆ Y`" -/
def EY (d : CheckData S C) (A : Finset C) : Finset (Finset S) :=
  splitFam (primeFam d.EB) (primeFam d.EM) A

/-- `μ_Y(A1) = ∑_{A2 ⊆ A1} μ_B'(A2) q_m^{|A1 \ A2|}` -/
def muY (d : CheckData S C) (A : Finset C) : ℝ :=
  ∑ A2 ∈ A.powerset, prime d.muB A2 * d.qm ^ (A \ A2).card

/-- filter rule, junk flag of the checked sector -/
def Jout [Fintype S] [Fintype C] (d : CheckData S C) (wmin : ℕ) : Finset (Finset S) :=
  (d.JA ∩ d.JB) ∪ univ.filter (fun F => F ∉ d.JA ∧ F ∉ d.JB ∧
    ∃ A0 ∈ powersetCard wmin (univ : Finset C), ∀ c ∈ A0, F ∈ d.DA c ∨ F ∈ d.Y c)

/-- inherited dirt at `c` (the three non-fresh clauses of the filter rule) -/
def inhD [Fintype S] (d : CheckData S C) (c : C) : Finset (Finset S) :=
  univ.filter (fun F => (F ∈ d.JA ∧ F ∉ d.JB ∧ F ∈ d.Y c) ∨ (F ∉ d.JA ∧ F ∈ d.JB ∧ F ∈ d.DA c)
    ∨ (F ∉ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DA c ∧ F ∈ d.Y c))

/-- filter rule, dirty set of the checked sector -/
def Dout [Fintype S] (d : CheckData S C) (c : C) : Finset (Finset S) := d.f c ∪ d.inhD c

/-- junk family -/
def EJ [Fintype C] (d : CheckData S C) (wmin : ℕ) : Finset (Finset S) :=
  pairFam d.EJA d.EJB ∪
    (powersetCard wmin (univ : Finset C)).biUnion (fun A0 => splitFam (primeFam d.EA) d.EY A0)

/-- junk weight of one attempt -/
def junkBound [Fintype C] (d : CheckData S C) (wmin : ℕ) : ℝ :=
  d.piA * d.piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
    ∑ A2 ∈ A0.powerset, prime d.muA A2 * d.muY (A0 \ A2)

/-- family for the inherited requirement on a nonempty set -/
def inhFam (d : CheckData S C) (A1 : Finset C) : Finset (Finset S) :=
  pairFam (d.EA A1) (d.EY A1) ∪ pairFam d.EJB (d.EA A1) ∪ pairFam d.EJA (d.EY A1)

/-- inherited moment on a nonempty set -/
def inh (d : CheckData S C) (A1 : Finset C) : ℝ :=
  d.muA A1 * d.muY A1 + d.piB * d.muA A1 + d.piA * d.muY A1

/-- dirt family -/
def ED (d : CheckData S C) (A0 : Finset C) : Finset (Finset S) :=
  splitFam (primeFam d.inhFam) (primeFam d.Ef) A0

/-- dirt moment of one attempt -/
def dirtBound (d : CheckData S C) (A0 : Finset C) : ℝ :=
  ∑ A1 ∈ A0.powerset, d.qg ^ (A0 \ A1).card * prime d.inh A1

/-- rejection family -/
def ERej [Fintype C] (d : CheckData S C) (ERstep : Finset (Finset S)) : Finset (Finset S) :=
  d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EA {c}) ∪ (univ.biUnion fun c => d.EB {c}) ∪ ERstep

/-- rejection weight `ν_A + ν_B + ρ_step` with `ν_X = π_X + ∑_c μ_X({c})` -/
def rejBound [Fintype C] (d : CheckData S C) (rhoStep : ℝ) : ℝ :=
  d.piA + d.piB + ∑ c, d.muA {c} + ∑ c, d.muB {c} + rhoStep

/-! Other (unchecked) sector: `J' = JA ∨ JB`, `D' = DA ∪ DB ∪ f`. -/

/-- other sector, dirty set -/
def DoutO (d : CheckData S C) (c : C) : Finset (Finset S) := d.DA c ∪ (d.DB c ∪ d.f c)

/-- other sector: family for "not `JB` and `A ⊆ DB ∪ f`" -/
def EBf (d : CheckData S C) (A : Finset C) : Finset (Finset S) :=
  splitFam (primeFam d.EB) (primeFam d.Ef) A

/-- other sector: `∑_{A2 ⊆ A} μ_B'(A2) q_g^{|A \ A2|}` -/
def muBf (d : CheckData S C) (A : Finset C) : ℝ :=
  ∑ A2 ∈ A.powerset, prime d.muB A2 * d.qg ^ (A \ A2).card

/-- other sector: dirt family -/
def EDO (d : CheckData S C) (A0 : Finset C) : Finset (Finset S) :=
  splitFam (primeFam d.EA) d.EBf A0

/-- other sector: dirt moment of one attempt -/
def dirtBoundO (d : CheckData S C) (A0 : Finset C) : ℝ :=
  ∑ A1 ∈ A0.powerset, prime d.muA A1 * d.muBf (A0 \ A1)

omit [DecidableEq C] in
lemma SA_sub (d : CheckData S C) : d.SA ⊆ d.Att := by
  intro x hx; simp [Att, hx]

omit [DecidableEq C] in
lemma SB_sub (d : CheckData S C) : d.SB ⊆ d.Att := by
  intro x hx; simp [Att, hx]

omit [DecidableEq C] in
lemma St_sub (d : CheckData S C) : d.St ⊆ d.Att := by
  intro x hx; simp [Att, hx]

/-- The filter rule for junk, literally. -/
lemma mem_Jout [Fintype S] [Fintype C] {d : CheckData S C} {wmin : ℕ} {F : Finset S} :
    F ∈ d.Jout wmin ↔ (F ∈ d.JA ∧ F ∈ d.JB) ∨ (F ∉ d.JA ∧ F ∉ d.JB ∧
      ∃ A0 : Finset C, A0.card = wmin ∧ ∀ c ∈ A0, F ∈ d.DA c ∨ (F ∈ d.DB c ∨ F ∈ d.Mc c)) := by
  unfold Jout Y
  rw [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro (h | ⟨-, ja, jb, A0, hA0, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ja, jb, A0, (Finset.mem_powersetCard.mp hA0).2,
        fun c hc => (h c hc).imp id Finset.mem_union.mp⟩
  · rintro (h | ⟨ja, jb, A0, hA0, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _, ja, jb, A0,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA0⟩,
        fun c hc => (h c hc).imp id Finset.mem_union.mpr⟩

omit [DecidableEq C] in
lemma mem_inhD [Fintype S] {d : CheckData S C} {c : C} {F : Finset S} :
    F ∈ d.inhD c ↔ (F ∈ d.JA ∧ F ∉ d.JB ∧ F ∈ d.Y c) ∨ (F ∉ d.JA ∧ F ∈ d.JB ∧ F ∈ d.DA c)
      ∨ (F ∉ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DA c ∧ F ∈ d.Y c) := by
  unfold inhD
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq C] in
/-- The filter rule for dirt, literally. -/
lemma mem_Dout [Fintype S] {d : CheckData S C} {c : C} {F : Finset S} :
    F ∈ d.Dout c ↔ F ∈ d.f c ∨ (F ∈ d.JA ∧ F ∉ d.JB ∧ (F ∈ d.DB c ∨ F ∈ d.Mc c))
      ∨ (F ∉ d.JA ∧ F ∈ d.JB ∧ F ∈ d.DA c)
      ∨ (F ∉ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DA c ∧ (F ∈ d.DB c ∨ F ∈ d.Mc c)) := by
  unfold Dout
  rw [Finset.mem_union, mem_inhD]
  unfold Y
  rw [Finset.mem_union]

omit [DecidableEq S] in
/-- `μ_Y(∅) = 1`, so the primed convention changes nothing for `μ_Y`. -/
lemma muY_empty (d : CheckData S C) : d.muY ∅ = 1 := by
  simp [muY, prime]

namespace Valid

variable [Fintype S] {d : CheckData S C} {w : S → ℝ}

omit [DecidableEq C] in
lemma src_biUnion_sub (hv : d.Valid w) (A : Finset C) : A.biUnion d.Src ⊆ d.St :=
  Finset.biUnion_subset.mpr (fun c _ => hv.src_sub c)

omit [DecidableEq C] in
lemma disj_B_M (hv : d.Valid w) (A : Finset C) : Disjoint d.SB (A.biUnion d.Src) :=
  Finset.disjoint_of_subset_right (hv.src_biUnion_sub A) hv.disjBt

omit [DecidableEq C] in
lemma disj_A_Y (hv : d.Valid w) (A : Finset C) :
    Disjoint d.SA (d.SB ∪ A.biUnion d.Src) :=
  Finset.disjoint_union_right.mpr
    ⟨hv.disjAB, Finset.disjoint_of_subset_right (hv.src_biUnion_sub A) hv.disjAt⟩

/-- The only place where locality of the step (`src_disj`) is used. -/
lemma disj_inh_f (hv : d.Valid w) (A0 A' : Finset C) :
    Disjoint (d.SA ∪ (d.SB ∪ A'.biUnion d.Src)) ((A0 \ A').biUnion d.Src) := by
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
  refine ⟨Finset.disjoint_of_subset_right (hv.src_biUnion_sub _) hv.disjAt,
    Finset.disjoint_of_subset_right (hv.src_biUnion_sub _) hv.disjBt, ?_⟩
  rw [Finset.disjoint_biUnion_left]
  intro c hc
  rw [Finset.disjoint_biUnion_right]
  intro c' hc'
  apply hv.src_disj
  rintro rfl
  exact (Finset.mem_sdiff.mp hc').2 hc

omit [DecidableEq C] in
lemma Y_sub_att (hv : d.Valid w) (A : Finset C) : d.SB ∪ A.biUnion d.Src ⊆ d.Att :=
  Finset.union_subset d.SB_sub ((hv.src_biUnion_sub A).trans d.St_sub)

omit [DecidableEq C] in
lemma inh_sub_att (hv : d.Valid w) (A : Finset C) :
    d.SA ∪ (d.SB ∪ A.biUnion d.Src) ⊆ d.Att :=
  Finset.union_subset d.SA_sub (hv.Y_sub_att A)

end Valid

end CheckData

section Check

variable [Fintype S] {d : CheckData S C} {w : S → ℝ}

/-! ### M1: union of the partner's dirt and the step dirt -/

theorem M1_covered (hv : d.Valid w) (A1 : Finset C) :
    Covered (momEv d.JB d.Y A1) (d.EY A1) := by
  unfold CheckData.EY
  refine splitFam_covered (X1 := momEv d.JB d.DB) (X2 := momEv ∅ d.Mc) ?_
    (prime_covered hv.DB_cov) (prime_covered hv.M_cov)
  intro F hF
  obtain ⟨jb, h⟩ := mem_momEv.mp hF
  have h' : ∀ c ∈ A1, F ∈ d.DB c ∨ F ∈ d.Mc c := fun c hc => Finset.mem_union.mp (h c hc)
  obtain ⟨A', hA', h1, h2⟩ := exists_split h'
  exact ⟨A', hA', mem_momEv.mpr ⟨jb, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩

theorem M1_support (hv : d.Valid w) (A1 : Finset C) :
    ∀ G ∈ d.EY A1, G ⊆ d.SB ∪ A1.biUnion d.Src := by
  unfold CheckData.EY
  refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
  · exact (prime_subset (T := fun _ => d.SB) hv.DB_sub A' G hG).trans Finset.subset_union_left
  · exact ((prime_subset hv.M_sub (A1 \ A') G hG).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)).trans
      Finset.subset_union_right

theorem M1_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A1 : Finset C) :
    weight w (d.EY A1) ≤ d.muY A1 := by
  unfold CheckData.EY CheckData.muY
  exact splitFam_weight_le hw (T1 := fun _ => d.SB) (T2 := fun A => A.biUnion d.Src)
    (m2 := fun A => d.qm ^ A.card)
    (prime_subset (T := fun _ => d.SB) hv.DB_sub) (prime_subset hv.M_sub)
    (fun A' _ => hv.disj_B_M _) (prime_weight hv.DB_wt) (prime_weight_pow hv.M_wt)

/-- M1, spelled out. The event "not `JB` and every `c ∈ A1` is in `DB c ∪ Mc c`" is covered,
by a family inside `SB ∪ St`, with weight at most
`∑_{A2 ⊆ A1} μ_B'(A2) q_m^{|A1 \ A2|}`. (Holds for every `A1`, also the empty one.) -/
theorem M1 (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A1 : Finset C) :
    ∃ GG : Finset (Finset S),
      Covered (univ.filter (fun F => F ∉ d.JB ∧ ∀ c ∈ A1, F ∈ d.DB c ∪ d.Mc c)) GG ∧
      (∀ G ∈ GG, G ⊆ d.SB ∪ d.St) ∧
      weight w GG ≤ ∑ A2 ∈ A1.powerset,
        (if A2 = ∅ then 1 else d.muB A2) * d.qm ^ (A1 \ A2).card :=
  ⟨d.EY A1, M1_covered hv A1,
    fun G hG => (M1_support hv A1 G hG).trans
      (Finset.union_subset_union (Finset.Subset.refl _) (hv.src_biUnion_sub A1)),
    M1_weight hw hv A1⟩

/-! ### M3: dirt -/

lemma inh_covered (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    Covered (momEv ∅ d.inhD A1) (d.inhFam A1) := by
  have hY := M1_covered hv A1
  have hA := hv.DA_cov A1 hne
  intro F hF
  have hall : ∀ c ∈ A1, (F ∈ d.JA ∧ F ∉ d.JB ∧ F ∈ d.Y c) ∨ (F ∉ d.JA ∧ F ∈ d.JB ∧ F ∈ d.DA c)
      ∨ (F ∉ d.JA ∧ F ∉ d.JB ∧ F ∈ d.DA c ∧ F ∈ d.Y c) :=
    fun c hc => CheckData.mem_inhD.mp ((mem_momEv.mp hF).2 c hc)
  obtain ⟨c0, hc0⟩ := hne
  unfold CheckData.inhFam
  rcases hall c0 hc0 with ⟨ja, jb, -⟩ | ⟨ja, jb, -⟩ | ⟨ja, jb, -, -⟩
  · -- only A is junk: `JA` and (not `JB`, `A1 ⊆ Y`)
    have hFY : F ∈ momEv d.JB d.Y A1 := mem_momEv.mpr ⟨jb, fun c hc => by
      rcases hall c hc with h | h | h
      · exact h.2.2
      · exact absurd ja h.1
      · exact absurd ja h.1⟩
    obtain ⟨G, hG, hGF⟩ := cover_inter hv.JA_cov hY F (Finset.mem_inter.mpr ⟨ja, hFY⟩)
    exact ⟨G, Finset.mem_union_right _ hG, hGF⟩
  · -- only B is junk: `JB` and (not `JA`, `A1 ⊆ DA`)
    have hFA : F ∈ momEv d.JA d.DA A1 := mem_momEv.mpr ⟨ja, fun c hc => by
      rcases hall c hc with h | h | h
      · exact absurd h.1 ja
      · exact h.2.2
      · exact h.2.2.1⟩
    obtain ⟨G, hG, hGF⟩ := cover_inter hv.JB_cov hA F (Finset.mem_inter.mpr ⟨jb, hFA⟩)
    exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_right _ hG), hGF⟩
  · -- neither is junk
    have hFA : F ∈ momEv d.JA d.DA A1 := mem_momEv.mpr ⟨ja, fun c hc => by
      rcases hall c hc with h | h | h
      · exact absurd h.1 ja
      · exact h.2.2
      · exact h.2.2.1⟩
    have hFY : F ∈ momEv d.JB d.Y A1 := mem_momEv.mpr ⟨jb, fun c hc => by
      rcases hall c hc with h | h | h
      · exact h.2.2
      · exact absurd h.2.1 jb
      · exact h.2.2.2⟩
    obtain ⟨G, hG, hGF⟩ := cover_inter hA hY F (Finset.mem_inter.mpr ⟨hFA, hFY⟩)
    exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_left _ hG), hGF⟩

lemma inh_subset (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    ∀ G ∈ d.inhFam A1, G ⊆ d.SA ∪ (d.SB ∪ A1.biUnion d.Src) := by
  intro G hG
  unfold CheckData.inhFam at hG
  rcases Finset.mem_union.mp hG with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact pairFam_subset (hv.DA_sub A1 hne) (M1_support hv A1) G h
    · refine (pairFam_subset hv.JB_sub (hv.DA_sub A1 hne) G h).trans ?_
      exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_right)
        Finset.subset_union_left
  · exact pairFam_subset hv.JA_sub (M1_support hv A1) G h

lemma inh_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) {A1 : Finset C} (hne : A1.Nonempty) :
    weight w (d.inhFam A1) ≤ d.inh A1 := by
  unfold CheckData.inhFam CheckData.inh
  refine (L2_weight_union hw _ _).trans
    (add_le_add ((L2_weight_union hw _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact weight_pairFam_le hw (hv.DA_sub A1 hne) (M1_support hv A1) (hv.disj_A_Y A1)
      (hv.DA_wt A1 hne) (M1_weight hw hv A1)
  · exact weight_pairFam_le hw hv.JB_sub (hv.DA_sub A1 hne) hv.disjAB.symm hv.JB_wt
      (hv.DA_wt A1 hne)
  · exact weight_pairFam_le hw hv.JA_sub (M1_support hv A1) (hv.disj_A_Y A1) hv.JA_wt
      (M1_weight hw hv A1)

/-- M3 cover, strong form: the hypothesis "not `J'`" is not needed. -/
theorem M3_covered_strong (hv : d.Valid w) (A0 : Finset C) :
    Covered (momEv ∅ d.Dout A0) (d.ED A0) := by
  unfold CheckData.ED
  refine splitFam_covered (X1 := momEv ∅ d.inhD) (X2 := momEv ∅ d.f) ?_
    (prime_covered fun _ h => inh_covered hv h) (prime_covered hv.f_cov)
  intro F hF
  obtain ⟨-, h⟩ := mem_momEv.mp hF
  have h' : ∀ c ∈ A0, F ∈ d.inhD c ∨ F ∈ d.f c :=
    fun c hc => (Finset.mem_union.mp (h c hc)).symm
  obtain ⟨A', hA', h1, h2⟩ := exists_split h'
  exact ⟨A', hA', mem_momEv.mpr ⟨by simp, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩

/-- M3 cover, as stated in the paper: "not `J'` and `A0 ⊆ D'`". -/
theorem M3_covered [Fintype C] (hv : d.Valid w) (wmin : ℕ) (A0 : Finset C) :
    Covered (momEv (d.Jout wmin) d.Dout A0) (d.ED A0) := by
  refine covered_mono ?_ (M3_covered_strong hv A0)
  intro F hF
  exact mem_momEv.mpr ⟨by simp, (mem_momEv.mp hF).2⟩

theorem M3_support (hv : d.Valid w) (A0 : Finset C) : ∀ G ∈ d.ED A0, G ⊆ d.Att := by
  unfold CheckData.ED
  refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
  · exact (prime_subset (T := fun A => d.SA ∪ (d.SB ∪ A.biUnion d.Src))
      (fun _ h => inh_subset hv h) A' G hG).trans (hv.inh_sub_att A')
  · exact ((prime_subset hv.f_sub (A0 \ A') G hG).trans (hv.src_biUnion_sub _)).trans d.St_sub

theorem M3_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A0 : Finset C) :
    weight w (d.ED A0) ≤ d.dirtBound A0 := by
  unfold CheckData.ED CheckData.dirtBound
  refine (splitFam_weight_le hw (T1 := fun A => d.SA ∪ (d.SB ∪ A.biUnion d.Src))
    (T2 := fun A => A.biUnion d.Src) (m1 := prime d.inh) (m2 := fun A => d.qg ^ A.card)
    (prime_subset fun _ h => inh_subset hv h) (prime_subset hv.f_sub)
    (fun A' _ => hv.disj_inh_f A0 A')
    (prime_weight fun _ h => inh_weight hw hv h) (prime_weight_pow hv.f_wt)).trans
    (le_of_eq ?_)
  exact Finset.sum_congr rfl fun A' _ => mul_comm _ _

/-- M3, spelled out. The event is `momEv (J') D' A0`, i.e. (by `mem_momEv`, `mem_Jout`,
`mem_Dout`) "not `J'` and every `c ∈ A0` is in `D' c`". -/
theorem M3 [Fintype C] {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (wmin : ℕ) (A0 : Finset C) :
    ∃ GG : Finset (Finset S),
      Covered (momEv (d.Jout wmin) d.Dout A0) GG ∧
      (∀ G ∈ GG, G ⊆ d.SA ∪ d.SB ∪ d.St) ∧
      weight w GG ≤ ∑ A1 ∈ A0.powerset, d.qg ^ (A0 \ A1).card *
        (if A1 = ∅ then 1 else
          d.muA A1 * d.muY A1 + d.piB * d.muA A1 + d.piA * d.muY A1) ∧
      Pr P (momEv (d.Jout wmin) d.Dout A0)
        ≤ ∑ A1 ∈ A0.powerset, d.qg ^ (A0 \ A1).card *
        (if A1 = ∅ then 1 else
          d.muA A1 * d.muY A1 + d.piB * d.muA A1 + d.piA * d.muY A1) :=
  ⟨d.ED A0, M3_covered hv wmin A0, M3_support hv A0, M3_weight hw hv A0,
    (L1_cover_bound hP hLS (M3_covered hv wmin A0)).trans (M3_weight hw hv A0)⟩

/-! ### M2: junk -/

theorem M2_covered [Fintype C] (hv : d.Valid w) (wmin : ℕ) :
    Covered (d.Jout wmin) (d.EJ wmin) := by
  unfold CheckData.Jout CheckData.EJ
  refine L2_cover_union (cover_inter hv.JA_cov hv.JB_cov) ?_
  refine covered_biUnion (Ev := fun A0 => univ.filter
    (fun F => F ∉ d.JA ∧ F ∉ d.JB ∧ ∀ c ∈ A0, F ∈ d.DA c ∨ F ∈ d.Y c)) ?_ ?_
  · intro F hF
    obtain ⟨-, ja, jb, A0, hA0, h⟩ := Finset.mem_filter.mp hF
    exact ⟨A0, hA0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ja, jb, h⟩⟩
  · intro A0 _
    refine splitFam_covered (X1 := momEv d.JA d.DA) (X2 := momEv d.JB d.Y) ?_
      (prime_covered hv.DA_cov) (fun A' => M1_covered hv A')
    intro F hF
    obtain ⟨-, ja, jb, h⟩ := Finset.mem_filter.mp hF
    obtain ⟨A', hA', h1, h2⟩ := exists_split h
    exact ⟨A', hA', mem_momEv.mpr ⟨ja, h1⟩, mem_momEv.mpr ⟨jb, h2⟩⟩

theorem M2_support [Fintype C] (hv : d.Valid w) (wmin : ℕ) :
    ∀ G ∈ d.EJ wmin, G ⊆ d.Att := by
  intro G hG
  unfold CheckData.EJ at hG
  rcases Finset.mem_union.mp hG with h | h
  · exact (pairFam_subset hv.JA_sub hv.JB_sub G h).trans
      (Finset.union_subset d.SA_sub d.SB_sub)
  · obtain ⟨A0, -, hG'⟩ := Finset.mem_biUnion.mp h
    refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_) G hG'
    · exact (prime_subset (T := fun _ => d.SA) hv.DA_sub A' G hG).trans d.SA_sub
    · exact (M1_support hv _ G hG).trans (hv.Y_sub_att _)

theorem M2_weight [Fintype C] (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (wmin : ℕ) :
    weight w (d.EJ wmin) ≤ d.junkBound wmin := by
  unfold CheckData.EJ CheckData.junkBound
  refine (L2_weight_union hw _ _).trans (add_le_add ?_ ?_)
  · exact weight_pairFam_le hw hv.JA_sub hv.JB_sub hv.disjAB hv.JA_wt hv.JB_wt
  · refine (weight_biUnion_le hw _ _).trans (Finset.sum_le_sum fun A0 _ => ?_)
    exact splitFam_weight_le hw (T1 := fun _ => d.SA)
      (T2 := fun A => d.SB ∪ A.biUnion d.Src)
      (prime_subset (T := fun _ => d.SA) hv.DA_sub) (fun A' => M1_support hv A')
      (fun A' _ => hv.disj_A_Y _) (prime_weight hv.DA_wt) (fun A' => M1_weight hw hv A')

/-- M2, spelled out. -/
theorem M2 [Fintype C] {P : Finset S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (wmin : ℕ) :
    ∃ GG : Finset (Finset S),
      Covered (d.Jout wmin) GG ∧ (∀ G ∈ GG, G ⊆ d.SA ∪ d.SB ∪ d.St) ∧
      weight w GG ≤ d.piA * d.piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
        ∑ A2 ∈ A0.powerset, (if A2 = ∅ then 1 else d.muA A2) * d.muY (A0 \ A2) ∧
      Pr P (d.Jout wmin) ≤ d.piA * d.piB + ∑ A0 ∈ powersetCard wmin (univ : Finset C),
        ∑ A2 ∈ A0.powerset, (if A2 = ∅ then 1 else d.muA A2) * d.muY (A0 \ A2) :=
  ⟨d.EJ wmin, M2_covered hv wmin, M2_support hv wmin, M2_weight hw hv wmin,
    (L1_cover_bound hP hLS (M2_covered hv wmin)).trans (M2_weight hw hv wmin)⟩

/-! ### The other sector (bonus; not one of M1-M5) -/

omit [DecidableEq C] in
theorem O_junk_covered (hv : d.Valid w) : Covered (d.JA ∪ d.JB) (d.EJA ∪ d.EJB) :=
  L2_cover_union hv.JA_cov hv.JB_cov

omit [DecidableEq C] in
theorem O_junk_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) :
    weight w (d.EJA ∪ d.EJB) ≤ d.piA + d.piB :=
  (L2_weight_union hw _ _).trans (add_le_add hv.JA_wt hv.JB_wt)

lemma Bf_covered (hv : d.Valid w) (A1 : Finset C) :
    Covered (momEv d.JB (fun c => d.DB c ∪ d.f c) A1) (d.EBf A1) := by
  unfold CheckData.EBf
  refine splitFam_covered (X1 := momEv d.JB d.DB) (X2 := momEv ∅ d.f) ?_
    (prime_covered hv.DB_cov) (prime_covered hv.f_cov)
  intro F hF
  obtain ⟨jb, h⟩ := mem_momEv.mp hF
  have h' : ∀ c ∈ A1, F ∈ d.DB c ∨ F ∈ d.f c := fun c hc => Finset.mem_union.mp (h c hc)
  obtain ⟨A', hA', h1, h2⟩ := exists_split h'
  exact ⟨A', hA', mem_momEv.mpr ⟨jb, h1⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩

lemma Bf_support (hv : d.Valid w) (A1 : Finset C) :
    ∀ G ∈ d.EBf A1, G ⊆ d.SB ∪ A1.biUnion d.Src := by
  unfold CheckData.EBf
  refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
  · exact (prime_subset (T := fun _ => d.SB) hv.DB_sub A' G hG).trans Finset.subset_union_left
  · exact ((prime_subset hv.f_sub (A1 \ A') G hG).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)).trans
      Finset.subset_union_right

lemma Bf_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A1 : Finset C) :
    weight w (d.EBf A1) ≤ d.muBf A1 := by
  unfold CheckData.EBf CheckData.muBf
  exact splitFam_weight_le hw (T1 := fun _ => d.SB) (T2 := fun A => A.biUnion d.Src)
    (m2 := fun A => d.qg ^ A.card)
    (prime_subset (T := fun _ => d.SB) hv.DB_sub) (prime_subset hv.f_sub)
    (fun A' _ => hv.disj_B_M _) (prime_weight hv.DB_wt) (prime_weight_pow hv.f_wt)

/-- Other sector, dirt: "neither flag, and `A0 ⊆ DA ∪ DB ∪ f`". -/
theorem O_dirt_covered (hv : d.Valid w) (A0 : Finset C) :
    Covered (momEv (d.JA ∪ d.JB) d.DoutO A0) (d.EDO A0) := by
  unfold CheckData.EDO
  refine splitFam_covered (X1 := momEv d.JA d.DA)
    (X2 := momEv d.JB (fun c => d.DB c ∪ d.f c)) ?_
    (prime_covered hv.DA_cov) (fun A' => Bf_covered hv A')
  intro F hF
  obtain ⟨hj, h⟩ := mem_momEv.mp hF
  have ja : F ∉ d.JA := fun h1 => hj (Finset.mem_union_left _ h1)
  have jb : F ∉ d.JB := fun h1 => hj (Finset.mem_union_right _ h1)
  have h' : ∀ c ∈ A0, F ∈ d.DA c ∨ F ∈ d.DB c ∪ d.f c :=
    fun c hc => Finset.mem_union.mp (h c hc)
  obtain ⟨A', hA', h1, h2⟩ := exists_split h'
  exact ⟨A', hA', mem_momEv.mpr ⟨ja, h1⟩, mem_momEv.mpr ⟨jb, h2⟩⟩

theorem O_dirt_support (hv : d.Valid w) (A0 : Finset C) : ∀ G ∈ d.EDO A0, G ⊆ d.Att := by
  unfold CheckData.EDO
  refine splitFam_subset (fun A' _ G hG => ?_) (fun A' _ G hG => ?_)
  · exact (prime_subset (T := fun _ => d.SA) hv.DA_sub A' G hG).trans d.SA_sub
  · exact (Bf_support hv _ G hG).trans (hv.Y_sub_att _)

theorem O_dirt_weight (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w) (A0 : Finset C) :
    weight w (d.EDO A0) ≤ d.dirtBoundO A0 := by
  unfold CheckData.EDO CheckData.dirtBoundO
  exact splitFam_weight_le hw (T1 := fun _ => d.SA)
    (T2 := fun A => d.SB ∪ A.biUnion d.Src)
    (prime_subset (T := fun _ => d.SA) hv.DA_sub) (fun A' => Bf_support hv A')
    (fun A' _ => hv.disj_A_Y _) (prime_weight hv.DA_wt) (fun A' => Bf_weight hw hv A')

/-! ### Rejection of one attempt -/

omit [DecidableEq C] in
theorem reject_covered [Fintype C] (hv : d.Valid w) {R Rstep ERstep : Finset (Finset S)}
    (hacc : ∀ F ∈ R, F ∈ d.JA ∨ F ∈ d.JB ∨ (∃ c, F ∈ d.DA c) ∨ (∃ c, F ∈ d.DB c) ∨ F ∈ Rstep)
    (hstep : Covered Rstep ERstep) : Covered R (d.ERej ERstep) := by
  intro F hF
  unfold CheckData.ERej
  have hJA : F ∈ d.JA → ∃ G ∈ d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EA {c}) ∪
      (univ.biUnion fun c => d.EB {c}) ∪ ERstep, G ⊆ F := by
    intro h
    obtain ⟨G, hG, hGF⟩ := hv.JA_cov F h
    exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hG))), hGF⟩
  have hJB : F ∈ d.JB → ∃ G ∈ d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EA {c}) ∪
      (univ.biUnion fun c => d.EB {c}) ∪ ERstep, G ⊆ F := by
    intro h
    obtain ⟨G, hG, hGF⟩ := hv.JB_cov F h
    exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hG))), hGF⟩
  rcases hacc F hF with h | h | ⟨c, h⟩ | ⟨c, h⟩ | h
  · exact hJA h
  · exact hJB h
  · by_cases ja : F ∈ d.JA
    · exact hJA ja
    · have hm : F ∈ momEv d.JA d.DA {c} := mem_momEv.mpr ⟨ja, fun c' hc' => by
        rw [Finset.mem_singleton.mp hc']; exact h⟩
      obtain ⟨G, hG, hGF⟩ := hv.DA_cov {c} (Finset.singleton_nonempty c) F hm
      have hG' : G ∈ univ.biUnion fun c => d.EA {c} :=
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hG⟩
      exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hG')), hGF⟩
  · by_cases jb : F ∈ d.JB
    · exact hJB jb
    · have hm : F ∈ momEv d.JB d.DB {c} := mem_momEv.mpr ⟨jb, fun c' hc' => by
        rw [Finset.mem_singleton.mp hc']; exact h⟩
      obtain ⟨G, hG, hGF⟩ := hv.DB_cov {c} (Finset.singleton_nonempty c) F hm
      have hG' : G ∈ univ.biUnion fun c => d.EB {c} :=
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hG⟩
      exact ⟨G, Finset.mem_union_left _ (Finset.mem_union_right _ hG'), hGF⟩
  · obtain ⟨G, hG, hGF⟩ := hstep F h
    exact ⟨G, Finset.mem_union_right _ hG, hGF⟩

omit [DecidableEq C] in
theorem reject_subset [Fintype C] (hv : d.Valid w) {ERstep : Finset (Finset S)}
    (hstep : ∀ G ∈ ERstep, G ⊆ d.St) : ∀ G ∈ d.ERej ERstep, G ⊆ d.Att := by
  intro G hG
  unfold CheckData.ERej at hG
  rcases Finset.mem_union.mp hG with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (hv.JA_sub G h).trans d.SA_sub
        · exact (hv.JB_sub G h).trans d.SB_sub
      · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
        exact (hv.DA_sub {c} (Finset.singleton_nonempty c) G hc).trans d.SA_sub
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp h
      exact (hv.DB_sub {c} (Finset.singleton_nonempty c) G hc).trans d.SB_sub
  · exact (hstep G h).trans d.St_sub

omit [DecidableEq C] in
theorem reject_weight [Fintype C] (hw : ∀ s, 0 ≤ w s) (hv : d.Valid w)
    {ERstep : Finset (Finset S)} {rhoStep : ℝ} (h : weight w ERstep ≤ rhoStep) :
    weight w (d.ERej ERstep) ≤ d.rejBound rhoStep := by
  unfold CheckData.ERej CheckData.rejBound
  have h1 := L2_weight_union hw (d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EA {c}) ∪
    (univ.biUnion fun c => d.EB {c})) ERstep
  have h2 := L2_weight_union hw (d.EJA ∪ d.EJB ∪ (univ.biUnion fun c => d.EA {c}))
    (univ.biUnion fun c => d.EB {c})
  have h3 := L2_weight_union hw (d.EJA ∪ d.EJB) (univ.biUnion fun c => d.EA {c})
  have h4 := L2_weight_union hw d.EJA d.EJB
  have h5 : weight w (univ.biUnion fun c => d.EA {c}) ≤ ∑ c, d.muA {c} :=
    (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun c _ => hv.DA_wt {c} (Finset.singleton_nonempty c))
  have h6 : weight w (univ.biUnion fun c => d.EB {c}) ≤ ∑ c, d.muB {c} :=
    (weight_biUnion_le hw _ _).trans
      (Finset.sum_le_sum fun c _ => hv.DB_wt {c} (Finset.singleton_nonempty c))
  linarith [hv.JA_wt, hv.JB_wt]

end Check

/-! ### M5: one retry level -/

section Retry

variable [Fintype S]

omit [Fintype S] in
/-- Support of the first-accepted-attempt family (not in stage 1). -/
lemma firstFam_subset {RR EE : ℕ → Finset (Finset S)} {A : ℕ → Finset S} (K : ℕ)
    (hR : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k) (hE : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k) :
    ∀ G ∈ firstFam RR EE K, G ⊆ (Finset.range K).biUnion A := by
  induction K with
  | zero =>
    intro G hG
    simp [firstFam] at hG
  | succ K ih =>
    intro G hG
    have up : ∀ {k}, k < K → k < K + 1 := fun h => Nat.lt_succ_of_lt h
    rw [Finset.range_add_one, Finset.biUnion_insert]
    rcases Finset.mem_union.mp hG with h | h
    · exact (ih (fun k hk => hR k (up hk)) (fun k hk => hE k (up hk)) G h).trans
        Finset.subset_union_right
    · obtain ⟨G1, h1, G2, h2, rfl⟩ := mem_pairFam.mp h
      exact Finset.union_subset
        ((prefixFam_subset K (fun j hj => hR j (up hj)) G1 h1).trans Finset.subset_union_right)
        ((hE K (Nat.lt_succ_self K) G2 h2).trans Finset.subset_union_left)

/-- Stage-1 L5 at the level of covers: the first-accepted-attempt event has a cover inside
the union of the attempts' sources, of weight `≤ c / (1 - ρ)`. -/
theorem M5_generic {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s)
    {R Ev RR EE : ℕ → Finset (Finset S)} {A : ℕ → Finset S} {rho c : ℝ} (K : ℕ)
    (hRc : ∀ k < K, Covered (R k) (RR k)) (hEc : ∀ k < K, Covered (Ev k) (EE k))
    (hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k) (hEsub : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k)
    (hdis : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (hR : ∀ k < K, weight w (RR k) ≤ rho) (hE : ∀ k < K, weight w (EE k) ≤ c)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hc0 : 0 ≤ c) :
    Covered (firstAccept R Ev K) (firstFam RR EE K) ∧
    (∀ G ∈ firstFam RR EE K, G ⊆ (Finset.range K).biUnion A) ∧
    weight w (firstFam RR EE K) ≤ c / (1 - rho) ∧
    Pr P (firstAccept R Ev K) ≤ c / (1 - rho) := by
  have hcov := L5_covered K hRc hEc
  have hwt : weight w (firstFam RR EE K) ≤ c / (1 - rho) := by
    calc weight w (firstFam RR EE K) ≤ c * ∑ j ∈ Finset.range K, rho ^ j :=
          L5_weight_le hw K hRsub hEsub hdis hR hE
      _ ≤ c * (1 / (1 - rho)) := mul_le_mul_of_nonneg_left (geom_bound hrho0 hrho1 K) hc0
      _ = c / (1 - rho) := by ring
  exact ⟨hcov, firstFam_subset K hRsub hEsub, hwt, (L1_cover_bound hP hLS hcov).trans hwt⟩

/-- The event "the delivered attempt `k` (first non-rejected, `k < K`) has `Ev k`". -/
def deliv (R Ev : ℕ → Finset (Finset S)) (K : ℕ) : Finset (Finset S) :=
  univ.filter (fun F => ∃ k ∈ Finset.range K,
    (∀ j ∈ Finset.range k, F ∈ R j) ∧ F ∉ R k ∧ F ∈ Ev k)

lemma mem_deliv {R Ev : ℕ → Finset (Finset S)} {K : ℕ} {F : Finset S} :
    F ∈ deliv R Ev K ↔ ∃ k < K, (∀ j < k, F ∈ R j) ∧ F ∉ R k ∧ F ∈ Ev k := by
  unfold deliv
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, k, hk, h1, h2, h3⟩
    exact ⟨k, Finset.mem_range.mp hk, fun j hj => h1 j (Finset.mem_range.mpr hj), h2, h3⟩
  · rintro ⟨k, hk, h1, h2, h3⟩
    exact ⟨Finset.mem_univ _, k, Finset.mem_range.mpr hk,
      fun j hj => h1 j (Finset.mem_range.mp hj), h2, h3⟩

lemma deliv_subset_firstAccept {R Ev : ℕ → Finset (Finset S)} {K : ℕ} :
    deliv R Ev K ⊆ firstAccept R Ev K := by
  intro F hF
  obtain ⟨k, hk, h1, -, h3⟩ := mem_deliv.mp hF
  exact (mem_firstAccept K).mpr ⟨k, hk, h1, h3⟩

omit [DecidableEq C] in
/-- The contract event of the DELIVERED block ("delivered flag off, `A0` inside the
delivered dirty set") is contained in the first-accepted-attempt event of the per-attempt
contract events. Uses that the delivered attempt is unique. -/
lemma deliv_mom_subset {R J : ℕ → Finset (Finset S)} {D : ℕ → C → Finset (Finset S)}
    {K : ℕ} {A0 : Finset C} (hne : A0.Nonempty) :
    momEv (deliv R J K) (fun c => deliv R (fun k => D k c) K) A0 ⊆
      firstAccept R (fun k => momEv (J k) (D k) A0) K := by
  intro F hF
  obtain ⟨hJ, hD⟩ := mem_momEv.mp hF
  obtain ⟨c0, hc0⟩ := hne
  obtain ⟨k, hk, h1, h2, -⟩ := mem_deliv.mp (hD c0 hc0)
  refine (mem_firstAccept K).mpr ⟨k, hk, h1, mem_momEv.mpr
    ⟨fun hj => hJ (mem_deliv.mpr ⟨k, hk, h1, h2, hj⟩), fun c hc => ?_⟩⟩
  obtain ⟨k', -, h1', h2', h3'⟩ := mem_deliv.mp (hD c hc)
  have hkk : k' = k := by
    rcases Nat.lt_trichotomy k' k with h | h | h
    · exact absurd (h1 k' h) h2'
    · exact h
    · exact absurd (h1' k h) h2
  subst hkk
  exact h3'

/-- M5: one retry level of one check, checked sector.

Attempts `k < K` have data `d k` satisfying the hypotheses, on pairwise disjoint sources.
Acceptance rule (hypothesis `hacc`): attempt `k` is rejected only if `JA`, or `JB`, or some
coordinate of A or of B is dirty, or a rejecting step event `Rstep k` occurs.

Conclusion: the block delivered by the first accepted attempt satisfies, on the union of
the attempts' sources, the contract with junk weight `cJ / (1 - ρ)` and moments
`cD A0 / (1 - ρ)`, where `cJ`, `cD A0` bound the M2 and M3 weights of the attempts and
`ρ` bounds `ν_A + ν_B + ρ_step`. -/
theorem M5_check [Fintype C] {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    (d : ℕ → CheckData S C) (wmin K : ℕ)
    (hv : ∀ k < K, (d k).Valid w)
    (hdis : ∀ i j, i < j → j < K → Disjoint (d i).Att (d j).Att)
    {R Rstep ERstep : ℕ → Finset (Finset S)} {rhoStep rho cJ : ℝ} {cD : Finset C → ℝ}
    (hacc : ∀ k < K, ∀ F ∈ R k, F ∈ (d k).JA ∨ F ∈ (d k).JB ∨ (∃ c, F ∈ (d k).DA c) ∨
      (∃ c, F ∈ (d k).DB c) ∨ F ∈ Rstep k)
    (hstep_cov : ∀ k < K, Covered (Rstep k) (ERstep k))
    (hstep_sub : ∀ k < K, ∀ G ∈ ERstep k, G ⊆ (d k).St)
    (hstep_wt : ∀ k < K, weight w (ERstep k) ≤ rhoStep)
    (hrho : ∀ k < K, (d k).rejBound rhoStep ≤ rho) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hcJ : ∀ k < K, (d k).junkBound wmin ≤ cJ) (hcJ0 : 0 ≤ cJ)
    (hcD : ∀ k < K, ∀ A0, (d k).dirtBound A0 ≤ cD A0) (hcD0 : ∀ A0, 0 ≤ cD A0) :
    (∃ GG : Finset (Finset S),
      Covered (deliv R (fun k => (d k).Jout wmin) K) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (d k).Att) ∧
      weight w GG ≤ cJ / (1 - rho)) ∧
    (∀ A0 : Finset C, A0.Nonempty → ∃ GG : Finset (Finset S),
      Covered (momEv (deliv R (fun k => (d k).Jout wmin) K)
        (fun c => deliv R (fun k => (d k).Dout c) K) A0) GG ∧
      (∀ G ∈ GG, G ⊆ (Finset.range K).biUnion fun k => (d k).Att) ∧
      weight w GG ≤ cD A0 / (1 - rho)) ∧
    Pr P (deliv R (fun k => (d k).Jout wmin) K) ≤ cJ / (1 - rho) ∧
    (∀ A0 : Finset C, A0.Nonempty →
      Pr P (momEv (deliv R (fun k => (d k).Jout wmin) K)
        (fun c => deliv R (fun k => (d k).Dout c) K) A0) ≤ cD A0 / (1 - rho)) := by
  have hRc : ∀ k < K, Covered (R k) ((d k).ERej (ERstep k)) :=
    fun k hk => reject_covered (hv k hk) (hacc k hk) (hstep_cov k hk)
  have hRsub : ∀ k < K, ∀ G ∈ (d k).ERej (ERstep k), G ⊆ (d k).Att :=
    fun k hk => reject_subset (hv k hk) (hstep_sub k hk)
  have hRw : ∀ k < K, weight w ((d k).ERej (ERstep k)) ≤ rho :=
    fun k hk => (reject_weight hw (hv k hk) (hstep_wt k hk)).trans (hrho k hk)
  have junk := M5_generic hP hLS hw (R := R) (Ev := fun k => (d k).Jout wmin)
    (RR := fun k => (d k).ERej (ERstep k)) (EE := fun k => (d k).EJ wmin)
    (A := fun k => (d k).Att) K hRc (fun k hk => M2_covered (hv k hk) wmin) hRsub
    (fun k hk => M2_support (hv k hk) wmin) hdis hRw
    (fun k hk => (M2_weight hw (hv k hk) wmin).trans (hcJ k hk)) hrho0 hrho1 hcJ0
  have dirt := fun A0 : Finset C => M5_generic hP hLS hw (R := R)
    (Ev := fun k => momEv ((d k).Jout wmin) (d k).Dout A0)
    (RR := fun k => (d k).ERej (ERstep k)) (EE := fun k => (d k).ED A0)
    (A := fun k => (d k).Att) K hRc (fun k hk => M3_covered (hv k hk) wmin A0) hRsub
    (fun k hk => M3_support (hv k hk) A0) hdis hRw
    (fun k hk => (M3_weight hw (hv k hk) A0).trans (hcD k hk A0)) hrho0 hrho1 (hcD0 A0)
  have cJd := covered_mono (deliv_subset_firstAccept (R := R)
    (Ev := fun k => (d k).Jout wmin) (K := K)) junk.1
  have cDd : ∀ A0 : Finset C, A0.Nonempty → Covered
      (momEv (deliv R (fun k => (d k).Jout wmin) K)
        (fun c => deliv R (fun k => (d k).Dout c) K) A0)
      (firstFam (fun k => (d k).ERej (ERstep k)) (fun k => (d k).ED A0) K) :=
    fun A0 hne => covered_mono (deliv_mom_subset (R := R) (J := fun k => (d k).Jout wmin)
      (D := fun k => (d k).Dout) (K := K) hne) (dirt A0).1
  exact ⟨⟨_, cJd, junk.2.1, junk.2.2.1⟩,
    fun A0 hne => ⟨_, cDd A0 hne, (dirt A0).2.1, (dirt A0).2.2.1⟩,
    (L1_cover_bound hP hLS cJd).trans junk.2.2.1,
    fun A0 hne => (L1_cover_bound hP hLS (cDd A0 hne)).trans (dirt A0).2.2.1⟩

end Retry

end FilterCalculus

#print axioms FilterCalculus.M4
#print axioms FilterCalculus.M1
#print axioms FilterCalculus.M2
#print axioms FilterCalculus.M3
#print axioms FilterCalculus.M3_covered_strong
#print axioms FilterCalculus.M5_generic
#print axioms FilterCalculus.M5_check
#print axioms FilterCalculus.CheckData.mem_Jout
#print axioms FilterCalculus.CheckData.mem_Dout
#print axioms FilterCalculus.O_junk_weight
#print axioms FilterCalculus.O_dirt_covered
#print axioms FilterCalculus.O_dirt_weight
#print axioms FilterCalculus.reject_covered
#print axioms FilterCalculus.reject_weight
#print axioms FilterCalculus.deliv_mom_subset

end FTQC
