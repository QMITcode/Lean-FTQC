/-
Local-stochastic noise factorizes over the truncated rectangles of a set of vertices.

`pr_allOf_le` is the general statement of the cover algebra for finitely many events: if each
event `E v`, `v ∈ T`, is covered by a family of location sets inside a region `A v`, and the
regions are pairwise disjoint, then the probability that all the events occur is at most the
product of the weights of the families. No independence is assumed: the noise only satisfies
`CoverAlgebra.LS`.

`bad_set_bound` applies it to the truncated extended rectangles of `TruncatedRegions`: the
probability that every vertex of a set `T` has a covered event inside its own rectangle,
truncated relative to `T`, is at most the product of the weights, with no factor for the
degree of the graph.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.ExRec.TruncatedRegions

namespace FTQC

namespace ExRec

open Finset CoverAlgebra

variable {S : Type*} [DecidableEq S] [Fintype S] {ι : Type*} [DecidableEq ι]

/-- The fault sets in which every event `E v`, `v ∈ T`, occurs. -/
def allOf (T : Finset ι) (E : ι → Finset (Finset S)) : Finset (Finset S) :=
  univ.filter (fun F => ∀ v ∈ T, F ∈ E v)

/-- Covers of finitely many events on pairwise disjoint regions combine into one cover of
their intersection whose weight is the product of the weights. -/
theorem exists_prodFam (w : S → ℝ) (E GG : ι → Finset (Finset S)) (A : ι → Finset S)
    (T : Finset ι) (hc : ∀ v ∈ T, Covered (E v) (GG v)) (hA : ∀ v ∈ T, ∀ G ∈ GG v, G ⊆ A v)
    (hd : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (A u) (A v)) :
    ∃ HH : Finset (Finset S), Covered (allOf T E) HH ∧ (∀ G ∈ HH, G ⊆ T.biUnion A) ∧
      weight w HH = ∏ v ∈ T, weight w (GG v) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, ?_, ?_, ?_⟩
    · intro F _
      exact ⟨∅, by simp, Finset.empty_subset _⟩
    · intro G hG
      simp only [Finset.mem_singleton] at hG
      simp [hG]
    · simp [weight, wpow]
  | insert a T ha ih =>
    obtain ⟨HH, h1, h2, h3⟩ := ih (fun v hv => hc v (mem_insert_of_mem hv))
      (fun v hv => hA v (mem_insert_of_mem hv))
      (fun u hu v hv => hd u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    have hdis : Disjoint (A a) (T.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro v hv
      exact hd a (mem_insert_self a T) v (mem_insert_of_mem hv) (by rintro rfl; exact ha hv)
    refine ⟨pairFam (GG a) HH, ?_, ?_, ?_⟩
    · have hE : allOf (insert a T) E = E a ∩ allOf T E := by
        ext F
        simp [allOf]
      rw [hE]
      exact cover_inter (hc a (mem_insert_self a T)) h1
    · intro G hG
      obtain ⟨G1, hG1, G2, hG2, rfl⟩ := mem_pairFam.mp hG
      rw [Finset.biUnion_insert]
      exact Finset.union_subset_union (hA a (mem_insert_self a T) G1 hG1) (h2 G2 hG2)
    · rw [L3_weight_eq (hA a (mem_insert_self a T)) h2 hdis, h3, Finset.prod_insert ha]

/-- Under local-stochastic noise, events covered on pairwise disjoint regions occur together
with probability at most the product of the weights of their covers. -/
theorem pr_allOf_le {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (E GG : ι → Finset (Finset S)) (A : ι → Finset S) (T : Finset ι)
    (hc : ∀ v ∈ T, Covered (E v) (GG v)) (hA : ∀ v ∈ T, ∀ G ∈ GG v, G ⊆ A v)
    (hd : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (A u) (A v)) :
    Pr P (allOf T E) ≤ ∏ v ∈ T, weight w (GG v) := by
  obtain ⟨HH, h1, _, h3⟩ := exists_prodFam w E GG A T hc hA hd
  exact (L1_cover_bound hP hLS h1).trans h3.le

variable {V W : Type*} [DecidableEq V]

/-- **Factorization over truncated extended rectangles.** `S` is the type of physical
locations and `comp` the component each lies in. If every vertex `v` of `T` has an event
covered by sets of locations inside its rectangle truncated relative to `T`, then all these
events occur together with probability at most the product of the weights. -/
theorem bad_set_bound {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (src dst : W → V) (comp : S → V ⊕ W) (T : Finset V) (E GG : V → Finset (Finset S))
    (hc : ∀ v ∈ T, Covered (E v) (GG v))
    (hA : ∀ v ∈ T, ∀ G ∈ GG v, G ⊆ region src dst comp (↑T) v) :
    Pr P (allOf T E) ≤ ∏ v ∈ T, weight w (GG v) :=
  pr_allOf_le hP hLS E GG (region src dst comp (↑T)) T hc hA
    (fun _ hu _ hv hne => region_disjoint src dst comp (↑T) hne (Finset.mem_coe.mpr hu)
      (Finset.mem_coe.mpr hv))

/-- The same with one bound `ε` for every vertex: probability at most `ε ^ |T|`. -/
theorem bad_set_bound_pow {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) (src dst : W → V) (comp : S → V ⊕ W) (T : Finset V)
    (E GG : V → Finset (Finset S)) (hc : ∀ v ∈ T, Covered (E v) (GG v))
    (hA : ∀ v ∈ T, ∀ G ∈ GG v, G ⊆ region src dst comp (↑T) v)
    {ε : ℝ} (hε : ∀ v ∈ T, weight w (GG v) ≤ ε) :
    Pr P (allOf T E) ≤ ε ^ T.card := by
  calc Pr P (allOf T E) ≤ ∏ v ∈ T, weight w (GG v) :=
        bad_set_bound hP hLS src dst comp T E GG hc hA
    _ ≤ ∏ _v ∈ T, ε := Finset.prod_le_prod (fun v _ => weight_nonneg hw _) hε
    _ = ε ^ T.card := by simp

end ExRec

end FTQC

#print axioms FTQC.ExRec.pr_allOf_le
#print axioms FTQC.ExRec.bad_set_bound
#print axioms FTQC.ExRec.bad_set_bound_pow
