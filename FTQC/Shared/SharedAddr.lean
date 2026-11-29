/-
Stage 5, T3: disjointness of the shared two-sector tree (`SharedTwo.lean`) derived from
addresses. An elementary piece of the physical realization is one of
* `leafO p`      the old region of the leaf instance at position `p`,
* `leafL p c`    the latest-step sources of that leaf at coordinate `c`,
* `stepO p k`    the non-fresh sources `St0` of the step of attempt `k` of the node at `p`
                 (these carry the partner-side step dirt `M` and the rejecting step events),
* `stepF p k c`  the fresh-dirt sources of that step at coordinate `c`.
If distinct addresses have disjoint source sets (`hbase`), every region hypothesis `DisjT`
of the shared tree holds. The corrected hypotheses of REPORT4 then read: `M` at `A` is covered
inside `St0 ∪ L(A)` (field of `GoodT`) and `St0` is disjoint from every fresh-dirt set
(derived here), so `M` and the rejecting step events avoid the fresh-dirt sources, and the
partner's side meets the survivor's latest step only at the same coordinates.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedTwo

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

/-- Addresses of the elementary pieces of a shared two-sector tree. -/
inductive SAddr (C : Type*) where
  | leafO (p : TPos) : SAddr C
  | leafL (p : TPos) (c : C) : SAddr C
  | stepO (p : TPos) (k : ℕ) : SAddr C
  | stepF (p : TPos) (k : ℕ) (c : C) : SAddr C

def SAddr.pos {C : Type*} : SAddr C → TPos
  | .leafO p => p
  | .leafL p _ => p
  | .stepO p _ => p
  | .stepF p _ _ => p

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

/-- the source set of an address -/
def TPhys.base (ph : TPhys S C) : SAddr C → Finset S
  | .leafO p => ph.leafT p
  | .leafL p c => ph.leafL p c
  | .stepO p k => ph.St0 p k
  | .stepF p k c => ph.Src p k c

lemma eq_of_mem_baseT {ph : TPhys S C}
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint (ph.base a) (ph.base b))
    {a b : SAddr C} {s : S} (ha : s ∈ ph.base a) (hb : s ∈ ph.base b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.mp (hbase a b h) ha hb

section Mem

variable [Fintype C]

lemma mem_oldR {TA SB St0 : Finset S} {SL : C → Finset S} {x : S} :
    x ∈ oldR TA SL SB St0 ↔ x ∈ TA ∨ (∃ c, x ∈ SL c) ∨ x ∈ SB ∨ x ∈ St0 := by
  simp only [oldR, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, or_assoc]

lemma mem_lastT (ph : TPhys S C) {x : S} (t : TTree C) (q : TPos) (c : C)
    (h : x ∈ lastT ph t q c) :
    ∃ a, x ∈ ph.base a ∧ (a = .leafL q c ∨ ∃ k, a = .stepF q k c) := by
  cases t with
  | leaf pi mu => exact ⟨.leafL q c, h, Or.inl rfl⟩
  | node y np l r =>
    simp only [lastT, Finset.mem_biUnion] at h
    obtain ⟨k, -, h⟩ := h
    exact ⟨.stepF q k c, h, Or.inr ⟨k, rfl⟩⟩

lemma last_pos {a : SAddr C} {q : TPos} {c : C} (h : a = .leafL q c ∨ ∃ k, a = .stepF q k c) :
    a.pos = q := by
  rcases h with rfl | ⟨k, rfl⟩ <;> rfl

/-- A source of the old region of the block at `q` lies in an address at or below `q`, and if
at `q` itself, then in its leaf old region or a non-fresh step region. -/
lemma mem_oldT (ph : TPhys S C) {x : S} :
    ∀ (t : TTree C) (q : TPos), x ∈ oldT ph t q →
      ∃ a, x ∈ ph.base a ∧ q <:+ a.pos ∧ (a.pos ≠ q ∨ a = .leafO q ∨ ∃ k, a = .stepO q k) := by
  intro t
  induction t with
  | leaf pi mu => intro q h; exact ⟨.leafO q, h, List.suffix_refl q, Or.inr (Or.inl rfl)⟩
  | node y np l r ihl ihr =>
    intro q h
    simp only [oldT, Finset.mem_biUnion] at h
    obtain ⟨k, -, h⟩ := h
    have below : ∀ (d : Bool) (a : SAddr C), (d, k) :: q <:+ a.pos →
        q <:+ a.pos ∧ a.pos ≠ q := fun d a hp =>
      ⟨(List.suffix_cons _ q).trans hp, fun he => sfx_not_self (he ▸ hp)⟩
    have lastb : ∀ (d : Bool) (t' : TTree C) (c : C), x ∈ lastT ph t' ((d, k) :: q) c →
        ∃ a, x ∈ ph.base a ∧ q <:+ a.pos ∧ (a.pos ≠ q ∨ a = .leafO q ∨ ∃ k, a = .stepO q k) :=
      fun d t' c h' => by
        obtain ⟨a, ha, hl⟩ := mem_lastT ph t' _ c h'
        have hp : (d, k) :: q <:+ a.pos := by simp only [last_pos hl, List.suffix_refl]
        exact ⟨a, ha, (below d a hp).1, Or.inl (below d a hp).2⟩
    rcases mem_oldR.mp h with h | ⟨c, h⟩ | h | h
    · obtain ⟨a, ha, hp, -⟩ := ihl _ h
      exact ⟨a, ha, (below false a hp).1, Or.inl (below false a hp).2⟩
    · exact lastb false l c h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a, ha, hp, -⟩ := ihr _ h
        exact ⟨a, ha, (below true a hp).1, Or.inl (below true a hp).2⟩
      · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.mp h
        exact lastb true r c h
    · exact ⟨.stepO q k, h, List.suffix_refl q, Or.inr (Or.inr ⟨k, rfl⟩)⟩

lemma mem_lastT_sfx (ph : TPhys S C) {x : S} {t : TTree C} {q : TPos} {c : C}
    (h : x ∈ lastT ph t q c) : ∃ a, x ∈ ph.base a ∧ q <:+ a.pos := by
  obtain ⟨a, ha, hl⟩ := mem_lastT ph t q c h
  exact ⟨a, ha, by simp only [last_pos hl, List.suffix_refl]⟩

lemma mem_whole (ph : TPhys S C) {x : S} {t : TTree C} {q : TPos}
    (h : x ∈ oldT ph t q ∪ univ.biUnion (lastT ph t q)) : ∃ a, x ∈ ph.base a ∧ q <:+ a.pos := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, ha, hp, -⟩ := mem_oldT ph t q h
    exact ⟨a, ha, hp⟩
  · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.mp h
    exact mem_lastT_sfx ph h

lemma mem_attT (ph : TPhys S C) {l r : TTree C} {p : TPos} {k : ℕ} {x : S}
    (h : x ∈ attR (oldT ph l ((false, k) :: p)) (lastT ph l ((false, k) :: p))
      (oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)))
      (ph.St0 p k) (ph.Src p k)) :
    ∃ a, x ∈ ph.base a ∧
      ((∃ d, (d, k) :: p <:+ a.pos) ∨ a = .stepO p k ∨ ∃ c, a = .stepF p k c) := by
  unfold attR at h
  rcases Finset.mem_union.mp h with h | h
  · rcases mem_oldR.mp h with h | ⟨c, h⟩ | h | h
    · obtain ⟨a, ha, hp, -⟩ := mem_oldT ph l _ h
      exact ⟨a, ha, Or.inl ⟨false, hp⟩⟩
    · obtain ⟨a, ha, hp⟩ := mem_lastT_sfx ph h
      exact ⟨a, ha, Or.inl ⟨false, hp⟩⟩
    · obtain ⟨a, ha, hp⟩ := mem_whole ph h
      exact ⟨a, ha, Or.inl ⟨true, hp⟩⟩
    · exact ⟨.stepO p k, h, Or.inr (Or.inl rfl)⟩
  · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.mp h
    exact ⟨.stepF p k c, h, Or.inr (Or.inr ⟨c, rfl⟩)⟩

end Mem

section Disj

variable [Fintype S] [Fintype C]

/-- Every region hypothesis of the shared two-sector tree follows from the address
condition. -/
theorem disj_of_baseT (ph : TPhys S C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint (ph.base a) (ph.base b)) :
    ∀ (t : TTree C) (p : TPos), DisjT ph t p := by
  have E : ∀ {a b : SAddr C} {x : S}, x ∈ ph.base a → x ∈ ph.base b → a = b :=
    fun ha hb => eq_of_mem_baseT hbase ha hb
  intro t
  induction t with
  | leaf pi mu =>
    intro p
    refine ⟨fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_,
      fun c c' hcc => Finset.disjoint_left.mpr fun x h1 h2 => ?_⟩
    · have h := E (a := .leafO p) (b := .leafL p c) h1 h2; cases h
    · exact hcc (SAddr.leafL.inj (E (a := .leafL p c) (b := .leafL p c') h1 h2)).2
  | node y np l r ihl ihr =>
    intro p
    refine ⟨fun k _ => ⟨ihl _, ihr _, ?_⟩, fun i j hij _ => ?_⟩
    · -- the structure of one attempt
      have hTA : ∀ {x}, x ∈ oldT ph l ((false, k) :: p) →
          ∃ a, x ∈ ph.base a ∧ (false, k) :: p <:+ a.pos := fun h => by
        obtain ⟨a, ha, hp, -⟩ := mem_oldT ph l _ h; exact ⟨a, ha, hp⟩
      have hSL : ∀ {x c}, x ∈ lastT ph l ((false, k) :: p) c →
          ∃ a, x ∈ ph.base a ∧ (false, k) :: p <:+ a.pos := fun h => mem_lastT_sfx ph h
      have hSB : ∀ {x}, x ∈ oldT ph r ((true, k) :: p) ∪ univ.biUnion (lastT ph r ((true, k) :: p)) →
          ∃ a, x ∈ ph.base a ∧ (true, k) :: p <:+ a.pos := fun h => mem_whole ph h
      have no_ft : ∀ {a : SAddr C}, (false, k) :: p <:+ a.pos → (true, k) :: p <:+ a.pos → False :=
        fun h1 h2 => Bool.false_ne_true (sfx_eq h1 h2).1
      have no_step : ∀ {d : Bool} {a : SAddr C}, (d, k) :: p <:+ a.pos → a.pos = p → False :=
        fun h1 h2 => sfx_not_self (h2 ▸ h1)
      refine
        { TB := Finset.disjoint_left.mpr fun x h1 h2 => ?_
          T0 := Finset.disjoint_left.mpr fun x h1 h2 => ?_
          TS := fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          LB := fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          L0 := fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          LS := fun c c' => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          B0 := Finset.disjoint_left.mpr fun x h1 h2 => ?_
          BS := fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          S0 := fun c => Finset.disjoint_left.mpr fun x h1 h2 => ?_
          SS := fun c c' hcc => Finset.disjoint_left.mpr fun x h1 h2 => ?_ }
      · obtain ⟨a, ha, hpa⟩ := hTA h1
        obtain ⟨b, hb, hpb⟩ := hSB h2
        obtain rfl := E ha hb
        exact no_ft hpa hpb
      · obtain ⟨a, ha, hpa⟩ := hTA h1
        obtain rfl := E (b := .stepO p k) ha h2
        exact no_step hpa rfl
      · obtain ⟨a, ha, hpa⟩ := hTA h1
        obtain rfl := E (b := .stepF p k c) ha h2
        exact no_step hpa rfl
      · obtain ⟨a, ha, hpa⟩ := hSL h1
        obtain ⟨b, hb, hpb⟩ := hSB h2
        obtain rfl := E ha hb
        exact no_ft hpa hpb
      · obtain ⟨a, ha, hpa⟩ := hSL h1
        obtain rfl := E (b := .stepO p k) ha h2
        exact no_step hpa rfl
      · obtain ⟨a, ha, hpa⟩ := hSL h1
        obtain rfl := E (b := .stepF p k c') ha h2
        exact no_step hpa rfl
      · obtain ⟨a, ha, hpa⟩ := hSB h1
        obtain rfl := E (b := .stepO p k) ha h2
        exact no_step hpa rfl
      · obtain ⟨a, ha, hpa⟩ := hSB h1
        obtain rfl := E (b := .stepF p k c) ha h2
        exact no_step hpa rfl
      · have h := E (a := .stepO p k) (b := .stepF p k c) h1 h2; cases h
      · exact hcc (SAddr.stepF.inj (E (a := .stepF p k c) (b := .stepF p k c') h1 h2)).2.2
    · -- different attempts
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨a, ha, hpa⟩ := mem_attT ph h1
      obtain ⟨b, hb, hpb⟩ := mem_attT ph h2
      obtain rfl := E ha hb
      have hne : i ≠ j := Nat.ne_of_lt hij
      rcases hpa with ⟨d, hd⟩ | rfl | ⟨c, rfl⟩
      · rcases hpb with ⟨d', hd'⟩ | he | ⟨c', he⟩
        · exact hne (sfx_eq hd hd').2
        · subst he; exact sfx_not_self hd
        · subst he; exact sfx_not_self hd
      · rcases hpb with ⟨d', hd'⟩ | he | ⟨c', he⟩
        · exact sfx_not_self hd'
        · exact hne (SAddr.stepO.inj he).2
        · cases he
      · rcases hpb with ⟨d', hd'⟩ | he | ⟨c', he⟩
        · exact sfx_not_self hd'
        · cases he
        · exact hne (SAddr.stepF.inj he).2.1

/-- The two-sector shared tree theorem with the region hypotheses derived from addresses. -/
theorem tree_contract_two_addr {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C)
    (hbase : ∀ a b : SAddr C, a ≠ b → Disjoint (ph.base a) (ph.base b))
    (t : TTree C) (p : TPos) (hadm : AdmT t) (hg : GoodT ph w t p) :
    ∀ s, Contract2 w (oldT ph t p) (lastT ph t p) ((blkT ph t p).1 s)
      ((blkT ph t p).2.1 s) ((blkT ph t p).2.2 s) ((numsT t).1 s) ((numsT t).2 s) :=
  tree_contract_two hw ph t p hadm hg (disj_of_baseT ph hbase t p)

end Disj

end Shared

#print axioms Shared.mem_oldT
#print axioms Shared.disj_of_baseT
#print axioms Shared.tree_contract_two_addr

end FTQC
