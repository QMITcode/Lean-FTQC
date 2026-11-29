/-
Truncated extended rectangles on an arbitrary circuit graph.

A circuit is a graph with vertices `V` (gate gadgets) and wires `W` (`src, dst : W → V`), each
wire carrying one error-correction gadget. A component of the circuit is a vertex gadget
(`Sum.inl v`) or a wire gadget (`Sum.inr e`). For a set `S` of vertices, the truncated
extended rectangle of `v` holds the gadget of `v`, the error correction on every wire into
`v`, and the error correction on every wire out of `v` whose target is not in `S`.

Proved here: the truncated rectangles of distinct members of `S` are disjoint; they shrink
when `S` grows; and the rule "a wire belongs to its target if the target is in `B`, else to
its source" assigns every component to exactly one vertex, inside that vertex's rectangle.

These are statements about sets of components only. That a bad extended rectangle forces a
malignant fault set inside its truncated rectangle (Aliferis, Gottesman and Preskill) is not
formalized here.
-/
import Mathlib

namespace FTQC

namespace ExRec

open Finset

variable {V W L : Type*}

/-- The component `c` lies in the truncated extended rectangle of `v` relative to `S`. -/
def InTrunc (src dst : W → V) (S : Set V) (v : V) : V ⊕ W → Prop
  | Sum.inl u => u = v
  | Sum.inr e => dst e = v ∨ (src e = v ∧ dst e ∉ S)

/-- Truncated rectangles of distinct members of `S` share no component. -/
theorem inTrunc_disjoint (src dst : W → V) (S : Set V) {v1 v2 : V} (hne : v1 ≠ v2)
    (h1 : v1 ∈ S) (h2 : v2 ∈ S) (c : V ⊕ W) :
    ¬ (InTrunc src dst S v1 c ∧ InTrunc src dst S v2 c) := by
  cases c with
  | inl u =>
    rintro ⟨a, b⟩
    exact hne (a.symm.trans b)
  | inr e =>
    rintro ⟨a | ⟨a1, a2⟩, b | ⟨b1, b2⟩⟩
    · exact hne (a.symm.trans b)
    · exact b2 (a ▸ h1)
    · exact a2 (b ▸ h2)
    · exact hne (a1.symm.trans b1)

/-- A truncated rectangle shrinks when the set grows. -/
theorem inTrunc_anti (src dst : W → V) {S B : Set V} (hSB : S ⊆ B) (v : V) (c : V ⊕ W) :
    InTrunc src dst B v c → InTrunc src dst S v c := by
  cases c with
  | inl u => exact id
  | inr e =>
    rintro (a | ⟨a1, a2⟩)
    · exact Or.inl a
    · exact Or.inr ⟨a1, fun h => a2 (hSB h)⟩

/-- The owner of a component under the cut rule: a wire belongs to its target when the target
is in `B`, and to its source otherwise. -/
noncomputable def cutOwner (src dst : W → V) (B : Set V) : V ⊕ W → V
  | Sum.inl u => u
  | Sum.inr e => by classical exact if dst e ∈ B then dst e else src e

/-- Every component lies in the truncated rectangle of its owner. -/
theorem inTrunc_cutOwner (src dst : W → V) (B : Set V) (c : V ⊕ W) :
    InTrunc src dst B (cutOwner src dst B c) c := by
  classical
  cases c with
  | inl u => rfl
  | inr e =>
    by_cases h : dst e ∈ B
    · simp [cutOwner, InTrunc, h]
    · simp [cutOwner, InTrunc, h]

/-- For a vertex of `B`, its truncated rectangle is exactly what it owns. -/
theorem inTrunc_iff_cutOwner (src dst : W → V) (B : Set V) {v : V} (hv : v ∈ B) (c : V ⊕ W) :
    InTrunc src dst B v c ↔ cutOwner src dst B c = v := by
  classical
  constructor
  · cases c with
    | inl u => exact id
    | inr e =>
      rintro (a | ⟨a1, a2⟩)
      · subst a
        simp [cutOwner, hv]
      · simp [cutOwner, a2, a1]
  · rintro rfl
    exact inTrunc_cutOwner src dst B c

/-! ### Physical locations -/

/-- The physical locations (each inside the component `comp x`) of the truncated rectangle of
`v` relative to `S`. -/
noncomputable def region [Fintype L] (src dst : W → V) (comp : L → V ⊕ W) (S : Set V) (v : V) :
    Finset L := by
  classical exact univ.filter (fun x => InTrunc src dst S v (comp x))

lemma mem_region [Fintype L] {src dst : W → V} {comp : L → V ⊕ W} {S : Set V} {v : V} {x : L} :
    x ∈ region src dst comp S v ↔ InTrunc src dst S v (comp x) := by
  classical
  simp [region]

theorem region_disjoint [Fintype L] [DecidableEq L] (src dst : W → V) (comp : L → V ⊕ W)
    (S : Set V) {v1 v2 : V} (hne : v1 ≠ v2) (h1 : v1 ∈ S) (h2 : v2 ∈ S) :
    Disjoint (region src dst comp S v1) (region src dst comp S v2) :=
  Finset.disjoint_left.mpr fun _ a b =>
    inTrunc_disjoint src dst S hne h1 h2 _ ⟨mem_region.mp a, mem_region.mp b⟩

theorem region_anti [Fintype L] (src dst : W → V) (comp : L → V ⊕ W) {S B : Set V}
    (hSB : S ⊆ B) (v : V) : region src dst comp B v ⊆ region src dst comp S v :=
  fun _ h => mem_region.mpr (inTrunc_anti src dst hSB v _ (mem_region.mp h))

end ExRec

end FTQC

#print axioms FTQC.ExRec.region_disjoint
#print axioms FTQC.ExRec.inTrunc_iff_cutOwner
