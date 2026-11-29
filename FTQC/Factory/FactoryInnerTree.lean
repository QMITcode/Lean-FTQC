/-
Stage 10B, part 2: the honest semantics of an inner purification tree and the soundness of
its `blkN` events (the filter rule and the acceptance rule at the inner level).

* `Loc`: the locations of a tree (leaf locations at a position, and the gate, partner
  measurement and survivor idle of attempt `k` of the node at a position, per coordinate).
  `locs t p` is the finite set of the locations of the tree `t` placed at position `p`; an
  embedding into a global `S` is a map `emb : Loc → S` injective on `locs t []`.
* `outT`: the error pattern (both sectors) of the block delivered at a position, as a function
  of the fault set `F` and of an arbitrary adversary `adv F s` (the Pauli a faulty location
  `s ∈ F` inserts, which may depend on all of `F`). A node runs the check of its sector on
  attempts `0, 1, …` (fresh inputs per attempt) and delivers the survivor of the first accepted
  attempt (the survivor of attempt `K - 1` if none is accepted).
* `physT`: the `Phys S (Fin 7)` of a tree: leaf junk = some junk-capable location of the
  sector faulty, leaf dirt at `c` = some location local at `c` faulty, `Mc` = gate or
  measurement at `c` faulty, `f` = gate or idle at `c` faulty, `Rstep` = some gate or
  measurement of the step faulty, and `R p k` = the SEMANTIC rejection of attempt `k`.
* `sound`: outside the junk event `(blkN ..).1 s`, the delivered sector-`s` pattern is
  `d + c` with `c` in the trivial group of the sector and `d` supported on the dirt
  `(blkN ..).2 s` (at every node and position, hence at the root).
* `accept_rule`: a rejected attempt implies a junk flag or a dirty coordinate of an input in
  the checked sector, or a faulty rejecting step location (gate or measurement).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Circuit.Pattern
import FTQC.Factory.FactoryInnerLeaf

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryInner

open CoverAlgebra FilterCalculus Stage3

abbrev T7 := NTree (Fin 7)

/-! ## 1. Locations and positions -/

/-- the locations of an inner tree: `leaf p j` = location `j < 16` of the leaf instance at
position `p`; `gate p k c`, `meas p k c`, `idle p k c` = the transversal CX gate, the partner
measurement and the survivor idle at coordinate `c` of attempt `k` of the node at `p` -/
inductive Loc
  | leaf (p : TPos) (j : ℕ)
  | gate (p : TPos) (k : ℕ) (c : Fin 7)
  | meas (p : TPos) (k : ℕ) (c : Fin 7)
  | idle (p : TPos) (k : ℕ) (c : Fin 7)
  deriving DecidableEq

/-- the 21 step locations of attempt `k` of the node at `p` -/
def stepLocs (p : TPos) (k : ℕ) : Finset Loc :=
  univ.image (Loc.gate p k) ∪ univ.image (Loc.meas p k) ∪ univ.image (Loc.idle p k)

lemma mem_stepLocs {ℓ : Loc} {p : TPos} {k : ℕ} :
    ℓ ∈ stepLocs p k ↔ ∃ c, ℓ = .gate p k c ∨ ℓ = .meas p k c ∨ ℓ = .idle p k c := by
  simp only [stepLocs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩)
    · exact ⟨c, Or.inl rfl⟩
    · exact ⟨c, Or.inr (Or.inl rfl)⟩
    · exact ⟨c, Or.inr (Or.inr rfl)⟩
  · rintro ⟨c, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨c, rfl⟩)
    · exact Or.inl (Or.inr ⟨c, rfl⟩)
    · exact Or.inr ⟨c, rfl⟩

/-- the (finite) set of locations of the tree `t` placed at position `p` -/
def locs : T7 → TPos → Finset Loc
  | .leaf _ _, p => (range 16).image (Loc.leaf p)
  | .node _ tp l r, p => (range tp.K).biUnion fun k =>
      locs l ((false, k) :: p) ∪ locs r ((true, k) :: p) ∪ stepLocs p k

lemma locs_l {x : Bool} {tp : Params} {l r : T7} {p : TPos} {k : ℕ} (hk : k < tp.K) :
    locs l ((false, k) :: p) ⊆ locs (.node x tp l r) p := by
  intro ℓ h
  simp only [locs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact ⟨k, hk, Or.inl (Or.inl h)⟩

lemma locs_r {x : Bool} {tp : Params} {l r : T7} {p : TPos} {k : ℕ} (hk : k < tp.K) :
    locs r ((true, k) :: p) ⊆ locs (.node x tp l r) p := by
  intro ℓ h
  simp only [locs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact ⟨k, hk, Or.inl (Or.inr h)⟩

lemma locs_step {x : Bool} {tp : Params} {l r : T7} {p : TPos} {k : ℕ} (hk : k < tp.K) :
    stepLocs p k ⊆ locs (.node x tp l r) p := by
  intro ℓ h
  simp only [locs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  exact ⟨k, hk, Or.inr h⟩

/-- the subtree reached by one step down -/
def child (d : Bool) (k : ℕ) : T7 → Option T7
  | .leaf _ _ => none
  | .node _ tp l r => if k < tp.K then some (if d then r else l) else none

/-- the subtree reached by a path read from the root down -/
def subAtR : T7 → List (Bool × ℕ) → Option T7
  | t, [] => some t
  | t, (d, k) :: q => (child d k t).bind fun t' => subAtR t' q

lemma subAtR_append : ∀ (q : List (Bool × ℕ)) (t : T7) (d : Bool) (k : ℕ),
    subAtR t (q ++ [(d, k)]) = (subAtR t q).bind (child d k)
  | [], t, d, k => by simp [subAtR]
  | (d', k') :: q, t, d, k => by
    simp only [List.cons_append, subAtR]
    rw [Option.bind_assoc]
    congr 1
    funext t'
    exact subAtR_append q t' d k

/-- the subtree of `t` at position `p` (positions are read from the instance up to the root) -/
def subAt (t : T7) (p : TPos) : Option T7 := subAtR t p.reverse

lemma subAt_child {t : T7} {x : Bool} {tp : Params} {l r : T7} {p : TPos} {k : ℕ}
    (h : subAt t p = some (.node x tp l r)) (hk : k < tp.K) (d : Bool) :
    subAt t ((d, k) :: p) = some (if d then r else l) := by
  unfold subAt at *
  rw [List.reverse_cons, subAtR_append, h]
  simp [child, hk]

/-! ## 2. Honest semantics -/

variable {S : Type*} [DecidableEq S]

/-- the fault value of a location: the adversary's Pauli if the location is faulty, else 0 -/
def val (emb : Loc → S) (adv : Finset S → S → V) (F : Finset S) (ℓ : Loc) : V :=
  if emb ℓ ∈ F then adv F (emb ℓ) else 0

lemma val_of_not {emb : Loc → S} {adv : Finset S → S → V} {F : Finset S} {ℓ : Loc}
    (h : emb ℓ ∉ F) : val emb adv F ℓ = 0 := by
  simp [val, h]

lemma mem_of_val {emb : Loc → S} {adv : Finset S → S → V} {F : Finset S} {ℓ : Loc}
    {a b : Bool} (h : val emb adv F ℓ a b ≠ 0) : emb ℓ ∈ F := by
  by_contra hn
  exact h (by simp [val, hn])

lemma mem_of_val' {emb : Loc → S} {adv : Finset S → S → V} {F : Finset S} {ℓ : Loc}
    (h : val emb adv F ℓ ≠ 0) : emb ℓ ∈ F := by
  by_contra hn
  exact h (val_of_not hn)

/-- the partner's measured pattern in the checked sector `x`: the transversal CX adds the
survivor's sector-`x` error to the partner's (`B.x += A.x`); then the partner-side gate fault
and the measurement flip -/
def mpat (x : Bool) (a b : E) (g m : Fin 7 → V) : Fin 7 → ZMod 2 :=
  fun c => a x c + b x c + (g c true x + m c false x)

/-- the survivor after the check of sector `x`: in sector `x` its own error, in the other
sector its own error plus the partner's (`A.(¬x) += B.(¬x)`), plus the survivor-side gate
fault and the idle fault, in both sectors. The survivor is not corrected. -/
def surv (x : Bool) (a b : E) (g i : Fin 7 → V) : E :=
  fun s c => if s = x then a s c + (g c false s + i c false s)
    else a s c + b s c + (g c false s + i c false s)

open Classical in
/-- the first `k < K` with `P k` (`K - 1` if there is none) -/
noncomputable def firstAcc (P : ℕ → Prop) (K : ℕ) : ℕ :=
  if h : ∃ k, k < K ∧ P k then Nat.find h else K - 1

lemma firstAcc_eq {P : ℕ → Prop} {K k0 : ℕ} (hk : k0 < K) (h0 : P k0)
    (hlt : ∀ j < k0, ¬ P j) : firstAcc P K = k0 := by
  classical
  unfold firstAcc
  split_ifs with h'
  · apply le_antisymm
    · exact Nat.find_min' h' ⟨hk, h0⟩
    · by_contra hc
      push Not at hc
      exact hlt _ hc (Nat.find_spec h').2
  · exact absurd ⟨k0, hk, h0⟩ h'

variable (kind : Bool) (emb : Loc → S) (adv : Finset S → S → V)

/-- **The honest delivered pattern** of the block of the tree `t` at position `p`, in both
sectors, for the fault set `F`. -/
noncomputable def outT (F : Finset S) : T7 → TPos → E
  | .leaf _ _, p => leafOut kind (fun j => val emb adv F (.leaf p j))
  | .node x tp l r, p =>
      let a : ℕ → E := fun k => outT F l ((false, k) :: p)
      let b : ℕ → E := fun k => outT F r ((true, k) :: p)
      let k0 := firstAcc (fun k => mpat x (a k) (b k) (fun c => val emb adv F (.gate p k c))
        (fun c => val emb adv F (.meas p k c)) ∈ triv kind x) tp.K
      surv x (a k0) (b k0) (fun c => val emb adv F (.gate p k0 c))
        (fun c => val emb adv F (.idle p k0 c))

/-- acceptance of attempt `k` of the node `(x, l, r)` at `p`: the measured pattern of the
partner lies in the trivial group of sector `x` (all detectors satisfied) -/
def accAt (F : Finset S) (x : Bool) (l r : T7) (p : TPos) (k : ℕ) : Prop :=
  mpat x (outT kind emb adv F l ((false, k) :: p)) (outT kind emb adv F r ((true, k) :: p))
    (fun c => val emb adv F (.gate p k c)) (fun c => val emb adv F (.meas p k c)) ∈ triv kind x

lemma outT_node (F : Finset S) (x : Bool) (tp : Params) (l r : T7) (p : TPos) :
    outT kind emb adv F (.node x tp l r) p =
      surv x (outT kind emb adv F l ((false, firstAcc (accAt kind emb adv F x l r p) tp.K) :: p))
        (outT kind emb adv F r ((true, firstAcc (accAt kind emb adv F x l r p) tp.K) :: p))
        (fun c => val emb adv F (.gate p (firstAcc (accAt kind emb adv F x l r p) tp.K) c))
        (fun c => val emb adv F (.idle p (firstAcc (accAt kind emb adv F x l r p) tp.K) c)) :=
  rfl

/-! ## 3. The physical data of a tree -/

variable [Fintype S]

open Classical in
/-- **The `Phys` of the tree `t`** (root at position `[]`). -/
noncomputable def physT (t : T7) : Phys S (Fin 7) where
  leafJ p s := univ.filter fun F => ∃ j, cls kind s j = .junk ∧ emb (.leaf p j) ∈ F
  leafD p s c := univ.filter fun F => ∃ j, cls kind s j = .loc c ∧ emb (.leaf p j) ∈ F
  leafSrc p := ((locs t []).filter fun ℓ => ∃ j, ℓ = .leaf p j).image emb
  St p k := ((locs t []).filter fun ℓ => ℓ ∈ stepLocs p k).image emb
  Src p k c := ((locs t []).filter fun ℓ =>
    ℓ = .gate p k c ∨ ℓ = .meas p k c ∨ ℓ = .idle p k c).image emb
  Mc p k c := univ.filter fun F => emb (.gate p k c) ∈ F ∨ emb (.meas p k c) ∈ F
  f p k _ c := univ.filter fun F => emb (.gate p k c) ∈ F ∨ emb (.idle p k c) ∈ F
  R p k := match subAt t p with
    | some (.node x _ l r) => univ.filter fun F => ¬ accAt kind emb adv F x l r p k
    | _ => ∅
  Rstep p k := univ.filter fun F => ∃ c, emb (.gate p k c) ∈ F ∨ emb (.meas p k c) ∈ F

section Mem

variable {kind emb adv} {t : T7} {F : Finset S}

lemma mem_leafJ {p : TPos} {s : Bool} : F ∈ (physT kind emb adv t).leafJ p s ↔
    ∃ j, cls kind s j = .junk ∧ emb (.leaf p j) ∈ F := by
  simp [physT]

lemma mem_leafD {p : TPos} {s : Bool} {c : Fin 7} : F ∈ (physT kind emb adv t).leafD p s c ↔
    ∃ j, cls kind s j = .loc c ∧ emb (.leaf p j) ∈ F := by
  simp [physT]

lemma mem_Mc {p : TPos} {k : ℕ} {c : Fin 7} : F ∈ (physT kind emb adv t).Mc p k c ↔
    emb (.gate p k c) ∈ F ∨ emb (.meas p k c) ∈ F := by
  simp [physT]

lemma mem_f {p : TPos} {k : ℕ} {s : Bool} {c : Fin 7} : F ∈ (physT kind emb adv t).f p k s c ↔
    emb (.gate p k c) ∈ F ∨ emb (.idle p k c) ∈ F := by
  simp [physT]

lemma mem_Rstep {p : TPos} {k : ℕ} : F ∈ (physT kind emb adv t).Rstep p k ↔
    ∃ c, emb (.gate p k c) ∈ F ∨ emb (.meas p k c) ∈ F := by
  simp [physT]

lemma mem_R {x : Bool} {tp : Params} {l r : T7} {p : TPos} {k : ℕ}
    (h : subAt t p = some (.node x tp l r)) :
    F ∈ (physT kind emb adv t).R p k ↔ ¬ accAt kind emb adv F x l r p k := by
  simp [physT, h]

end Mem

/-! ## 4. One check -/

/-- the split invariant of a block: outside the junk event `J`, the pattern `a` is `d + c`
with `c ∈ G` (`a + d ∈ G` in characteristic two) and `d` supported on the dirt `D` -/
def Inv (G : AddSubgroup (Fin 7 → ZMod 2)) (F : Finset S) (J : Finset (Finset S))
    (D : Fin 7 → Finset (Finset S)) (a : Fin 7 → ZMod 2) : Prop :=
  F ∉ J → ∃ d : Fin 7 → ZMod 2, a + d ∈ G ∧ ∀ i, d i ≠ 0 → F ∈ D i

/-- a pattern of the trivial group supported on fewer than `w_min` coordinates is zero -/
lemma eq_zero_of_small {G : AddSubgroup (Fin 7 → ZMod 2)} {wmin : ℕ}
    (hW : ∀ g ∈ G, g ≠ 0 → wmin ≤ wt g) {g : Fin 7 → ZMod 2} (hg : g ∈ G)
    {U : Finset (Fin 7)} (hU : ∀ i, g i ≠ 0 → i ∈ U) (hc : U.card < wmin) : g = 0 := by
  by_contra h
  have h1 := hW g hg h
  have h2 := wt_le_of_sub hU
  omega

/-- **The filter rule, checked sector, one accepted attempt.** Survivor pattern `a`, partner
pattern `b`, partner-side step pattern `y` (gate + measurement), survivor-side fresh pattern
`z` (gate + idle); accepted: `a + b + y ∈ G`. Outside `Jout` the survivor's output `a + z` is
split with dirt in `Dout`. -/
lemma check_x {G : AddSubgroup (Fin 7 → ZMod 2)} {wmin : ℕ}
    (hW : ∀ g ∈ G, g ≠ 0 → wmin ≤ wt g)
    {F : Finset S} {JA JB : Finset (Finset S)} {DA DB Mc f : Fin 7 → Finset (Finset S)}
    {a b y z : Fin 7 → ZMod 2} (hA : Inv G F JA DA a) (hB : Inv G F JB DB b)
    (hy : ∀ i, y i ≠ 0 → F ∈ Mc i) (hz : ∀ i, z i ≠ 0 → F ∈ f i) (hacc : a + b + y ∈ G)
    (hJ : F ∉ (evData JA JB DA DB Mc f).Jout wmin) :
    ∃ d : Fin 7 → ZMod 2, (a + z) + d ∈ G ∧
      ∀ i, d i ≠ 0 → F ∈ (evData JA JB DA DB Mc f).Dout i := by
  have hJ1 : F ∉ JA ∩ JB := fun h => hJ (Finset.mem_union_left _ h)
  have hJ2 : ¬ (F ∉ JA ∧ F ∉ JB ∧ ∃ A0 ∈ powersetCard wmin (univ : Finset (Fin 7)),
      ∀ c ∈ A0, F ∈ DA c ∨ F ∈ DB c ∨ F ∈ Mc c) := by
    intro h
    apply hJ
    simp only [CheckData.Jout, evData, CheckData.Y, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr h
  have hD1 : ∀ i, F ∈ f i → F ∈ (evData JA JB DA DB Mc f).Dout i :=
    fun i h => Finset.mem_union_left _ h
  have hD2 : ∀ i, ((F ∈ JA ∧ F ∉ JB ∧ F ∈ DB i ∪ Mc i) ∨ (F ∉ JA ∧ F ∈ JB ∧ F ∈ DA i) ∨
      (F ∉ JA ∧ F ∉ JB ∧ F ∈ DA i ∧ F ∈ DB i ∪ Mc i)) →
      F ∈ (evData JA JB DA DB Mc f).Dout i :=
    fun i h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  by_cases hjA : F ∈ JA <;> by_cases hjB : F ∈ JB
  · exact absurd (Finset.mem_inter.mpr ⟨hjA, hjB⟩) hJ1
  · obtain ⟨dB, hdB, hdBs⟩ := hB hjB
    refine ⟨y + dB + z, ?_, fun i hi => ?_⟩
    · have h := G.add_mem hacc hdB
      have e : a + z + (y + dB + z) = a + b + y + (b + dB) := by c2
      rw [e]; exact h
    · rcases add_ne_zero_or hi with h | h
      · rcases add_ne_zero_or h with h' | h'
        · exact hD2 i (Or.inl ⟨hjA, hjB, Finset.mem_union_right _ (hy i h')⟩)
        · exact hD2 i (Or.inl ⟨hjA, hjB, Finset.mem_union_left _ (hdBs i h')⟩)
      · exact hD1 i (hz i h)
  · obtain ⟨dA, hdA, hdAs⟩ := hA hjA
    refine ⟨dA + z, ?_, fun i hi => ?_⟩
    · have e : a + z + (dA + z) = a + dA := by c2
      rw [e]; exact hdA
    · rcases add_ne_zero_or hi with h | h
      · exact hD2 i (Or.inr (Or.inl ⟨hjA, hjB, hdAs i h⟩))
      · exact hD1 i (hz i h)
  · obtain ⟨dA, hdA, hdAs⟩ := hA hjA
    obtain ⟨dB, hdB, hdBs⟩ := hB hjB
    set U : Finset (Fin 7) := univ.filter (fun c => F ∈ DA c ∨ F ∈ DB c ∪ Mc c) with hUdef
    have hU : U.card < wmin := by
      by_contra hc
      push Not at hc
      obtain ⟨A0, hA0, hcard⟩ := Finset.exists_subset_card_eq hc
      exact hJ2 ⟨hjA, hjB, A0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        fun c hc => (Finset.mem_filter.mp (hA0 hc)).2.imp id Finset.mem_union.mp⟩
    have hw : dA + dB + y ∈ G := by
      have h := G.add_mem (G.add_mem hdA hdB) hacc
      have e : a + dA + (b + dB) + (a + b + y) = dA + dB + y := by c2
      rwa [e] at h
    have h0 : dA + dB + y = 0 := by
      refine eq_zero_of_small hW hw (U := U) (fun i hi => ?_) hU
      rw [hUdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases add_ne_zero_or hi with h | h
      · rcases add_ne_zero_or h with h' | h'
        · exact Or.inl (hdAs i h')
        · exact Or.inr (Finset.mem_union_left _ (hdBs i h'))
      · exact Or.inr (Finset.mem_union_right _ (hy i h))
    refine ⟨dA + z, ?_, fun i hi => ?_⟩
    · have e : a + z + (dA + z) = a + dA := by c2
      rw [e]; exact hdA
    · rcases add_ne_zero_or hi with h | h
      · have hi0 := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi0
        have hY : F ∈ DB i ∪ Mc i := by
          by_cases hb : dB i = 0
          · by_cases hyi : y i = 0
            · exfalso; apply h; rw [hb, hyi] at hi0; simpa using hi0
            · exact Finset.mem_union_right _ (hy i hyi)
          · exact Finset.mem_union_left _ (hdBs i hb)
        exact hD2 i (Or.inr (Or.inr ⟨hjA, hjB, hdAs i h, hY⟩))
      · exact hD1 i (hz i h)

/-- **The other sector, one attempt**: output `a + b + z` (the partner's other-sector error
flows to the survivor), split with dirt in `DoutO`, outside `JA ∪ JB`. -/
lemma check_o {G : AddSubgroup (Fin 7 → ZMod 2)}
    {F : Finset S} {JA JB : Finset (Finset S)} {DA DB Mc f : Fin 7 → Finset (Finset S)}
    {a b z : Fin 7 → ZMod 2} (hA : Inv G F JA DA a) (hB : Inv G F JB DB b)
    (hz : ∀ i, z i ≠ 0 → F ∈ f i) (hJ : F ∉ JA ∪ JB) :
    ∃ d : Fin 7 → ZMod 2, (a + b + z) + d ∈ G ∧
      ∀ i, d i ≠ 0 → F ∈ (evData JA JB DA DB Mc f).DoutO i := by
  obtain ⟨dA, hdA, hdAs⟩ := hA (fun h => hJ (Finset.mem_union_left _ h))
  obtain ⟨dB, hdB, hdBs⟩ := hB (fun h => hJ (Finset.mem_union_right _ h))
  refine ⟨dA + dB + z, ?_, fun i hi => ?_⟩
  · have e : a + b + z + (dA + dB + z) = a + dA + (b + dB) := by c2
    rw [e]; exact G.add_mem hdA hdB
  · show F ∈ DA i ∪ (DB i ∪ f i)
    rcases add_ne_zero_or hi with h | h
    · rcases add_ne_zero_or h with h' | h'
      · exact Finset.mem_union_left _ (hdAs i h')
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hdBs i h'))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hz i h))

/-! ## 5. The tree: soundness of the `blkN` events -/

/-- every node's `w_min` is at most the minimum weight of the trivial group of its sector -/
def WminOK (kind : Bool) : T7 → Prop
  | .leaf _ _ => True
  | .node x tp l r => tp.wmin ≤ wminOf kind x ∧ WminOK kind l ∧ WminOK kind r

/-- **Soundness (the filter rule, the other-sector rule and the retry logic of `nodeEvF`).**
For every subtree `t'` of `t` at position `p`, every fault set and every sector, outside the
junk event `(blkN ..).1 s` the delivered pattern is a dirt pattern supported on
`(blkN ..).2 s` plus an element of the trivial group of the sector. -/
theorem sound (t : T7) : ∀ (t' : T7) (p : TPos), subAt t p = some t' → WminOK kind t' →
    ∀ (F : Finset S) (s : Bool), Inv (triv kind s) F ((blkN (physT kind emb adv t) t' p).1 s)
      ((blkN (physT kind emb adv t) t' p).2 s) (outT kind emb adv F t' p s) := by
  intro t'
  induction t' with
  | leaf pi mu =>
    intro p _ _ F s hF
    change F ∉ (physT kind emb adv t).leafJ p s at hF
    have hv : ∀ i, cls kind s i = .junk → val emb adv F (.leaf p i) = 0 :=
      fun i hi => val_of_not (fun hin => hF (mem_leafJ.mpr ⟨i, hi, hin⟩))
    obtain ⟨d, hd, hds⟩ := leaf_sound kind s _ hv
    refine ⟨d, hd, fun c hc => ?_⟩
    obtain ⟨i, hi, hcl⟩ := hds c hc
    change F ∈ (physT kind emb adv t).leafD p s c
    exact mem_leafD.mpr ⟨i, hcl, mem_of_val' hi⟩
  | node x tp l r ihl ihr =>
    intro p hp hW F s hF
    obtain ⟨hWx, hWl, hWr⟩ := hW
    set ph := physT kind emb adv t with hph
    have hR : ∀ k, F ∈ ph.R p k ↔ ¬ accAt kind emb adv F x l r p k := fun k => mem_R hp
    have hl : ∀ k < tp.K, subAt t ((false, k) :: p) = some l := fun k hk => by
      simpa using subAt_child hp hk false
    have hr : ∀ k < tp.K, subAt t ((true, k) :: p) = some r := fun k hk => by
      simpa using subAt_child hp hk true
    have hb : blkN ph (.node x tp l r) p = nodeEvF ph tp x p
        (fun k => blkN ph l ((false, k) :: p)) (fun k => blkN ph r ((true, k) :: p)) := rfl
    rw [hb] at hF ⊢
    simp only [nodeEvF, Finset.mem_union, not_or] at hF
    obtain ⟨hdel, hpre⟩ := hF
    rw [mem_prefixEv] at hpre
    push Not at hpre
    have hex : ∃ k, k < tp.K ∧ accAt kind emb adv F x l r p k := by
      obtain ⟨j, hj, hjR⟩ := hpre
      exact ⟨j, hj, by_contra fun h => hjR ((hR j).mpr h)⟩
    classical
    have hk0 := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ¬ accAt kind emb adv F x l r p j :=
      fun j hj h => Nat.find_min hex hj ⟨lt_trans hj hk0.1, h⟩
    set k0 := Nat.find hex with hk0def
    have hfa : firstAcc (accAt kind emb adv F x l r p) tp.K = k0 :=
      firstAcc_eq hk0.1 hk0.2 hmin
    have hpre0 : ∀ j < k0, F ∈ ph.R p j := fun j hj => (hR j).mpr (hmin j hj)
    have hnr0 : F ∉ ph.R p k0 := fun h => (hR k0).mp h hk0.2
    rw [outT_node, hfa]
    have hIl := fun s' => ihl ((false, k0) :: p) (hl k0 hk0.1) hWl F s'
    have hIr := fun s' => ihr ((true, k0) :: p) (hr k0 hk0.1) hWr F s'
    have hdeliv : ∀ (D : ℕ → Finset (Finset S)), F ∈ D k0 → F ∈ deliv (ph.R p) D tp.K :=
      fun D h => mem_deliv.mpr ⟨k0, hk0.1, hpre0, hnr0, h⟩
    have hEv := fun h => hdel (hdeliv _ h)
    by_cases hs : s = x
    · subst hs
      simp only [if_true] at hEv
      have hWG : ∀ g ∈ triv kind s, g ≠ 0 → tp.wmin ≤ wt g :=
        fun g hg h0 => hWx.trans (triv_wmin kind s g hg h0)
      obtain ⟨d, hd, hds⟩ := check_x hWG (hIl s) (hIr s)
        (y := fun c => val emb adv F (.gate p k0 c) true s + val emb adv F (.meas p k0 c) false s)
        (z := fun c => val emb adv F (.gate p k0 c) false s + val emb adv F (.idle p k0 c) false s)
        (Mc := ph.Mc p k0) (f := ph.f p k0 s)
        (fun i hi => by
          rcases add_ne_zero_or hi with h | h
          · exact mem_Mc.mpr (Or.inl (mem_of_val h))
          · exact mem_Mc.mpr (Or.inr (mem_of_val h)))
        (fun i hi => by
          rcases add_ne_zero_or hi with h | h
          · exact mem_f.mpr (Or.inl (mem_of_val h))
          · exact mem_f.mpr (Or.inr (mem_of_val h)))
        hk0.2 hEv
      refine ⟨d, ?_, fun i hi => ?_⟩
      · have e : surv s (outT kind emb adv F l ((false, k0) :: p))
            (outT kind emb adv F r ((true, k0) :: p))
            (fun c => val emb adv F (.gate p k0 c)) (fun c => val emb adv F (.idle p k0 c)) s =
            outT kind emb adv F l ((false, k0) :: p) s +
              fun c => val emb adv F (.gate p k0 c) false s + val emb adv F (.idle p k0 c) false s := by
          funext c; simp [surv]
        rw [e]; exact hd
      · refine hdeliv _ ?_
        try simp only [eq_self_iff_true, if_true]
        exact hds i hi
    · simp only [hs, if_false] at hEv
      obtain ⟨d, hd, hds⟩ := check_o (hIl s) (hIr s)
        (z := fun c => val emb adv F (.gate p k0 c) false s + val emb adv F (.idle p k0 c) false s)
        (Mc := ph.Mc p k0) (f := ph.f p k0 s)
        (fun i hi => by
          rcases add_ne_zero_or hi with h | h
          · exact mem_f.mpr (Or.inl (mem_of_val h))
          · exact mem_f.mpr (Or.inr (mem_of_val h)))
        hEv
      refine ⟨d, ?_, fun i hi => ?_⟩
      · have e : surv x (outT kind emb adv F l ((false, k0) :: p))
            (outT kind emb adv F r ((true, k0) :: p))
            (fun c => val emb adv F (.gate p k0 c)) (fun c => val emb adv F (.idle p k0 c)) s =
            outT kind emb adv F l ((false, k0) :: p) s + outT kind emb adv F r ((true, k0) :: p) s +
              fun c => val emb adv F (.gate p k0 c) false s + val emb adv F (.idle p k0 c) false s := by
          funext c; simp [surv, hs]
        rw [e]; exact hd
      · refine hdeliv _ ?_
        try simp only [hs, if_false]
        exact hds i hi

/-- **Soundness at the root.** -/
theorem sound_root (t : T7) (hW : WminOK kind t) (F : Finset S) (s : Bool) :
    F ∉ (blkN (physT kind emb adv t) t []).1 s →
    ∃ d : Fin 7 → ZMod 2, outT kind emb adv F t [] s + d ∈ triv kind s ∧
      ∀ i, d i ≠ 0 → F ∈ (blkN (physT kind emb adv t) t []).2 s i :=
  sound kind emb adv t t [] rfl hW F s

/-- **The acceptance rule, from the semantics.** A rejected attempt `k` of the node at `p`
implies: the survivor input or the partner input is junk in the checked sector, or has a dirty
coordinate in it, or a gate or measurement location of the step is faulty. -/
theorem accept_rule (t : T7) {x : Bool} {tp : Params} {l r : T7} {p : TPos}
    (hp : subAt t p = some (.node x tp l r)) (hW : WminOK kind (.node x tp l r)) {k : ℕ}
    (hk : k < tp.K) (F : Finset S) (hF : F ∈ (physT kind emb adv t).R p k) :
    F ∈ (blkN (physT kind emb adv t) l ((false, k) :: p)).1 x ∨
      F ∈ (blkN (physT kind emb adv t) r ((true, k) :: p)).1 x ∨
      (∃ c, F ∈ (blkN (physT kind emb adv t) l ((false, k) :: p)).2 x c) ∨
      (∃ c, F ∈ (blkN (physT kind emb adv t) r ((true, k) :: p)).2 x c) ∨
      F ∈ (physT kind emb adv t).Rstep p k := by
  rw [mem_R hp] at hF
  obtain ⟨_, hWl, hWr⟩ := hW
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hl : subAt t ((false, k) :: p) = some l := by simpa using subAt_child hp hk false
  have hr : subAt t ((true, k) :: p) = some r := by simpa using subAt_child hp hk true
  obtain ⟨dA, hdA, hdAs⟩ := sound kind emb adv t l _ hl hWl F x h1
  obtain ⟨dB, hdB, hdBs⟩ := sound kind emb adv t r _ hr hWr F x h2
  have hdA0 : dA = 0 := funext fun i => by_contra fun hne => h3 i (hdAs i hne)
  have hdB0 : dB = 0 := funext fun i => by_contra fun hne => h4 i (hdBs i hne)
  rw [hdA0, add_zero] at hdA
  rw [hdB0, add_zero] at hdB
  have hst : ∀ c, emb (.gate p k c) ∉ F ∧ emb (.meas p k c) ∉ F := fun c =>
    ⟨fun h => h5 (mem_Rstep.mpr ⟨c, Or.inl h⟩), fun h => h5 (mem_Rstep.mpr ⟨c, Or.inr h⟩)⟩
  apply hF
  unfold accAt
  have e : mpat x (outT kind emb adv F l ((false, k) :: p)) (outT kind emb adv F r ((true, k) :: p))
      (fun c => val emb adv F (.gate p k c)) (fun c => val emb adv F (.meas p k c)) =
      outT kind emb adv F l ((false, k) :: p) x + outT kind emb adv F r ((true, k) :: p) x := by
    funext c
    simp [mpat, val_of_not (hst c).1, val_of_not (hst c).2]
  rw [e]
  exact (triv kind x).add_mem hdA hdB

end FactoryInner

#print axioms FactoryInner.sound
#print axioms FactoryInner.sound_root
#print axioms FactoryInner.accept_rule

end FTQC
