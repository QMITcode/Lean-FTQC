/-
Stage 12, part 3: covers of source sets by symbolic locations (`Cov`), the disjointness tool
`disj_Cov` (from `embG_injOn` alone), the static facts of the program's cones (decided), and
the covers of every source set the hypotheses mention: program cones (per coordinate, per
column), readings, the factories' old regions `T2`, latest-step regions `L2` and latest-step
cones `stat`.
-/
import Mathlib
import FTQC.Assembly.AssemblyBasic

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared Closure

/-! ## 1. Covers -/

/-- `A` is covered by the images of symbolic locations of the run with property `P` -/
def Cov (P : GLoc → Prop) (A : Finset S) : Prop := ∀ y ∈ A, ∃ g ∈ Univ, P g ∧ embG g = y

theorem disj_Cov {P P' : GLoc → Prop} {A B : Finset S} (hA : Cov P A) (hB : Cov P' B)
    (h : ∀ g, P g → P' g → False) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  obtain ⟨g, hg, hP, rfl⟩ := hA y hyA
  obtain ⟨g', hg', hP', he⟩ := hB _ hyB
  have : g' = g := embG_injOn hg' hg he
  subst this
  exact h _ hP hP'

lemma Cov.mono {P P' : GLoc → Prop} {A B : Finset S} (hA : Cov P A) (hBA : B ⊆ A)
    (hPP : ∀ g, P g → P' g) : Cov P' B := fun y hy => by
  obtain ⟨g, hg, hP, he⟩ := hA y (hBA hy)
  exact ⟨g, hg, hPP g hP, he⟩

lemma Cov.sub {P : GLoc → Prop} {A B : Finset S} (hA : Cov P A) (hBA : B ⊆ A) : Cov P B :=
  hA.mono hBA fun _ h => h

lemma Cov.weak {P P' : GLoc → Prop} {A : Finset S} (hA : Cov P A) (hPP : ∀ g, P g → P' g) :
    Cov P' A := hA.mono (Finset.Subset.refl _) hPP

lemma Cov_union {P : GLoc → Prop} {A B : Finset S} (hA : Cov P A) (hB : Cov P B) :
    Cov P (A ∪ B) := fun y hy => by
  rcases Finset.mem_union.mp hy with h | h
  exacts [hA y h, hB y h]

lemma Cov_biUnion {P : GLoc → Prop} {β : Type*} {s : Finset β} {f : β → Finset S}
    (h : ∀ x ∈ s, Cov P (f x)) : Cov P (s.biUnion f) := fun y hy => by
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
  exact h x hx y hy

section Run

variable (adv : Finset S → S → V)

/-- from the covers of factory `b` -/
lemma Cov_of_Cv (b : Fin 3) {P : SLoc → Prop} {A : Finset S} (h : (ctx adv b).Cv (tree b) P A) :
    Cov (fun g => ∃ y, g = .fac b y ∧ P y) A := by
  intro z hz
  obtain ⟨x, hx, hP, rfl⟩ := h z hz
  exact ⟨.fac b x, fac_mem_Univ hx, ⟨x, rfl, hP⟩, (ctx_emb adv b x hx).symm⟩

/-! ## 2. Regions of the factories -/

/-- old region of factory `b` (an address below the root, or the root's leaf-old / step-old) -/
def OldAt (b : Fin 3) (g : GLoc) : Prop :=
  ∃ y, g = .fac b y ∧ ((saddr y).pos ≠ [] ∨ saddr y = .leafO [] ∨ ∃ k, saddr y = .stepO [] k)

/-- latest-step region of factory `b` at column `c` -/
def LastAt (b : Fin 3) (c : Fin 7) (g : GLoc) : Prop :=
  ∃ y, g = .fac b y ∧ (saddr y = .leafL [] c ∨ ∃ k, saddr y = .stepF [] k c)

/-- anything of factory `b` -/
def FacAt (b : Fin 3) (g : GLoc) : Prop := ∃ y, g = .fac b y

lemma base_Cov (b : Fin 3) (a : SAddr (Fin 7)) :
    Cov (fun g => ∃ y, g = .fac b y ∧ saddr y = a) ((phB adv b).base a) :=
  Cov_of_Cv adv b (OCtx.Cv_base (X := ctx adv b) (t := tree b) (evB adv b) a)

theorem T2_Cov (b : Fin 3) : Cov (OldAt b) (oldT (phB adv b) (tree b).forget []) := by
  intro z hz
  obtain ⟨a, ha, -, hpos⟩ := mem_oldT (phB adv b) _ [] hz
  obtain ⟨g, hg, ⟨y, rfl, hy⟩, he⟩ := base_Cov adv b a z ha
  exact ⟨_, hg, ⟨y, rfl, by rw [hy]; exact hpos⟩, he⟩

theorem L2_Cov (b : Fin 3) (c : Fin 7) : Cov (LastAt b c) (lastT (phB adv b) (tree b).forget [] c) := by
  intro z hz
  obtain ⟨a, ha, hl⟩ := mem_lastT (phB adv b) _ [] c hz
  obtain ⟨g, hg, ⟨y, rfl, hy⟩, he⟩ := base_Cov adv b a z ha
  exact ⟨_, hg, ⟨y, rfl, by rw [hy]; exact hl⟩, he⟩

theorem stat_last (b : Fin 3) (c : Fin 7) (s : Bool) (i : Fin 7) :
    Cov (LastAt b c) (((ctx adv b).stat (tree b) []).1 c s i) :=
  (L2_Cov adv b c).sub ((OCtx.stat_sub_last (X := ctx adv b) (t := tree b) (ev := evB adv b)
    (tree b) [] rfl c s).1 i)

theorem stat_rd_last (b : Fin 3) (c : Fin 7) (s : Bool) (a : ORd × Bool)
    (ha : a ∈ ((ctx adv b).stat (tree b) []).2 c s) :
    Cov (LastAt b c) (R1f kindG embAG adv (lift b a)) :=
  (L2_Cov adv b c).sub ((OCtx.stat_sub_last (X := ctx adv b) (t := tree b) (ev := evB adv b)
    (tree b) [] rfl c s).2 a ha)

/-- per coordinate -/
def CoordAt (i : Fin 7) (g : GLoc) : Prop :=
  (∃ κ c, g = .prog κ c i) ∨ ∃ b o, g = .fac b (.inl o) ∧ o.coord = i

theorem stat_coord (b : Fin 3) (c : Fin 7) (s : Bool) (i : Fin 7) :
    Cov (CoordAt i) (((ctx adv b).stat (tree b) []).1 c s i) := by
  intro y hy
  rw [OCtx.stat_L] at hy
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
  have hm := statL_mem ho
  exact ⟨.fac b (.inl o), fac_mem_Univ (OCtx.inl_mem_TLs (X := ctx adv b) hm.1),
    Or.inr ⟨b, o, rfl, hm.2.2.1⟩, rfl⟩

/-! ## 3. Static facts of the program's cones -/

theorem prog_static : ∀ k : Fin 10,
    (∀ κ ∈ (ecOf ConeDemo.prog2 k.val).cls, κ.1 < 10) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k.val).slots,
      q.1 ∈ ({2, 3, 6, 7} : Finset ℕ) ∧ q.2 = secAt ConeDemo.prog2 k.val) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k.val).k2, q.2 = secAt ConeDemo.prog2 k.val) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k.val).k2, ∀ q' ∈ (ecOf ConeDemo.prog2 k.val).k2,
      tb q.1 = tb q'.1 → q = q') ∧
    (ecOf ConeDemo.prog2 k.val).slots.Nodup := by
  decide

lemma ecOf_big {k : ℕ} (hk : 10 ≤ k) : ecOf ConeDemo.prog2 k = ICone.nil := by
  have h : ConeDemo.prog2[k]? = none := List.getElem?_eq_none (by simp [ConeDemo.prog2]; omega)
  simp [ecOf, h]

theorem prog_static' (k : ℕ) :
    (∀ κ ∈ (ecOf ConeDemo.prog2 k).cls, κ.1 < 10) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k).slots,
      q.1 ∈ ({2, 3, 6, 7} : Finset ℕ) ∧ q.2 = secAt ConeDemo.prog2 k) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k).k2, q.2 = secAt ConeDemo.prog2 k) ∧
    (∀ q ∈ (ecOf ConeDemo.prog2 k).k2, ∀ q' ∈ (ecOf ConeDemo.prog2 k).k2,
      tb q.1 = tb q'.1 → q = q') ∧
    (ecOf ConeDemo.prog2 k).slots.Nodup := by
  by_cases hk : k < 10
  · exact prog_static ⟨k, hk⟩
  · rw [ecOf_big (by omega)]
    simp [ICone.nil]

/-! ## 4. Covers of the program's cones -/

/-- program sources at column `c` -/
def ProgAt (c : Fin 7) (g : GLoc) : Prop := (∃ κ i, g = .prog κ c i) ∨ ∃ k ℓ, g = .pin k c ℓ

/-- everything of column `c` (program, or a factory's latest step at `c`) -/
def ColAt (c : Fin 7) (g : GLoc) : Prop := ProgAt c g ∨ ∃ b, LastAt b c g

/-- the sources of reading `r` -/
def RdAt : R1 → GLoc → Prop
  | .inl r, g => ∃ ℓ, g = .pin r.1 r.2 ℓ
  | .inr r, g => ∃ ℓ, g = .fac r.1 (.inr (r.2, ℓ))

theorem Lc_coord (k : ℕ) (c i : Fin 7) : Cov (CoordAt i) ((M adv).Lc (ecOf ConeDemo.prog2 k) c i) := by
  intro y hy
  rcases Model.mem_Lc.mp hy with ⟨κ, hκ, rfl⟩ | ⟨q, hq, hy⟩
  · exact ⟨.prog κ c i, prog_mem_Univ ((prog_static' k).1 κ hκ), Or.inl ⟨κ, c, rfl⟩, rfl⟩
  · exact stat_coord adv (tb q.1) c q.2 i y hy

theorem Lc_col (k : ℕ) (c i : Fin 7) : Cov (ColAt c) ((M adv).Lc (ecOf ConeDemo.prog2 k) c i) := by
  intro y hy
  rcases Model.mem_Lc.mp hy with ⟨κ, hκ, rfl⟩ | ⟨q, hq, hy⟩
  · exact ⟨.prog κ c i, prog_mem_Univ ((prog_static' k).1 κ hκ), Or.inl (Or.inl ⟨κ, i, rfl⟩), rfl⟩
  · obtain ⟨g, hg, hP, he⟩ := stat_last adv (tb q.1) c q.2 i y hy
    exact ⟨g, hg, Or.inr ⟨_, hP⟩, he⟩

/-- the readings of a program cone -/
theorem mem_Ac_prog {k : ℕ} {c : Fin 7} {a : R1 × Bool}
    (ha : a ∈ (M adv).Ac (ecOf ConeDemo.prog2 k) c) :
    a.2 = secAt ConeDemo.prog2 k ∧
    ((∃ k', a.1 = .inl (k', c) ∧ (k', c) ∈ progRds) ∨
     (∃ q ∈ (ecOf ConeDemo.prog2 k).k2, ∃ a' ∈ ((ctx adv (tb q.1)).stat (tree (tb q.1)) []).2 c q.2,
        a = lift (tb q.1) a')) := by
  rcases Model.mem_Ac.mp ha with ⟨q, hq, rfl⟩ | ⟨q, hq, ha⟩
  · have h := (prog_static' k).2.1 q hq
    refine ⟨h.2, Or.inl ⟨q.1, rfl, ?_⟩⟩
    simp only [progRds, Finset.mem_product, Finset.mem_univ, and_true]
    exact h.1
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    have h2 : a'.2 = q.2 := by
      rw [OCtx.stat_R] at ha'
      exact (statR_mem ha').2.2.1
    refine ⟨?_, Or.inr ⟨q, hq, a', ha', rfl⟩⟩
    show a'.2 = _
    rw [h2]; exact (prog_static' k).2.2.1 q hq

lemma stat_rd_mem {b : Fin 3} {c : Fin 7} {s : Bool} {a : ORd × Bool}
    (ha : a ∈ ((ctx adv b).stat (tree b) []).2 c s) : a.1 ∈ oRds (tree b) [] := by
  rw [OCtx.stat_R] at ha
  exact (statR_mem ha).1

theorem R1_Cov_prog {k' : ℕ} {c : Fin 7} (h : (k', c) ∈ progRds) (s : Bool) :
    Cov (fun g => RdAt (.inl (k', c)) g ∧ ProgAt c g) (R1f kindG embAG adv (.inl (k', c), s)) := by
  intro y hy
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (OCtx.srcN_physT_sub _ _ _ _ _ _ hy)
  refine ⟨.pin k' c ℓ, pin_mem_Univ h hℓ, ⟨⟨ℓ, rfl⟩, Or.inr ⟨k', ℓ, rfl⟩⟩, ?_⟩
  show embG (.pin k' c ℓ) = if (k', c) ∈ progRds then embG (.pin k' c ℓ) else embG (.dum ℓ)
  rw [if_pos h]

theorem R1_Cov_fac {b : Fin 3} {r : ORd} (h : r ∈ oRds (tree b) []) (s : Bool) :
    Cov (RdAt (.inr (b, r))) (R1f kindG embAG adv (.inr (b, r), s)) := by
  intro y hy
  obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp (OCtx.srcN_physT_sub _ _ _ _ _ _ hy)
  refine ⟨.fac b (.inr (r, ℓ)), fac_mem_Univ (OCtx.inr_mem_TLs (X := ctx adv b) h hℓ), ⟨ℓ, rfl⟩, ?_⟩
  show embG _ = if r ∈ oRds (tree b) [] then embG (.fac b (.inr (r, ℓ))) else embG (.dum ℓ)
  rw [if_pos h]

lemma RdAt_disj {r r' : R1} (h : r ≠ r') (g : GLoc) (h1 : RdAt r g) (h2 : RdAt r' g) : False := by
  rcases r with ⟨k, c⟩ | ⟨b, x⟩ <;> rcases r' with ⟨k', c'⟩ | ⟨b', x'⟩
  · obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨ℓ', h2⟩ := h2
    simp only [GLoc.pin.injEq] at h2
    exact h (by rw [h2.1, h2.2.1])
  · obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨ℓ', h2⟩ := h2; cases h2
  · obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨ℓ', h2⟩ := h2; cases h2
  · obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨ℓ', h2⟩ := h2
    simp only [GLoc.fac.injEq, Sum.inr.injEq, Prod.mk.injEq] at h2
    exact h (by rw [h2.1, h2.2.1])

/-- the sources of a reading of a program cone -/
theorem Ac_R1_Cov {k : ℕ} {c : Fin 7} {a : R1 × Bool}
    (ha : a ∈ (M adv).Ac (ecOf ConeDemo.prog2 k) c) :
    Cov (fun g => RdAt a.1 g ∧ ColAt c g) (R1f kindG embAG adv a) := by
  rcases (mem_Ac_prog adv ha).2 with ⟨k', h1, h2⟩ | ⟨q, hq, a', ha', rfl⟩
  · obtain ⟨r, s⟩ := a
    simp only at h1
    subst h1
    exact (R1_Cov_prog adv h2 s).weak fun g h => ⟨h.1, Or.inl h.2⟩
  · intro y hy
    obtain ⟨g, hg, hP, he⟩ := R1_Cov_fac adv (stat_rd_mem adv ha') a'.2 y hy
    obtain ⟨g', hg', hP', he'⟩ := stat_rd_last adv (tb q.1) c q.2 a' ha' y hy
    have : g' = g := embG_injOn hg' hg (he'.trans he.symm)
    subst this
    exact ⟨g', hg, ⟨hP, Or.inr ⟨_, hP'⟩⟩, he⟩

/-- the whole cone of a program event lies at its column -/
theorem regP_col (r : ℕ × Fin 7) : Cov (ColAt r.2) (regP adv r) := by
  unfold regP
  refine Cov_union (Cov_biUnion fun i _ => Lc_col adv r.1 r.2 i) (Cov_biUnion fun a ha => ?_)
  have ha' := List.mem_dedup.mp (List.mem_toFinset.mp ha)
  exact (Ac_R1_Cov adv ha').weak fun g h => h.2

end Run

end Assembly

end FTQC
