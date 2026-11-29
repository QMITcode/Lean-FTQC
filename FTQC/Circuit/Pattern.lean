/-
Stage 9, part 1: binary patterns and codes.

A pattern on a finite set of coordinates `I` is a function `I → ZMod 2`. A `Code I` for one
Pauli sector consists of two subgroups `Stb ≤ Nrm` of patterns (stabilizer-type and
normalizer-type patterns: `C⊥` and `C` for a CSS code), a radius `t`, a decoder `dec` with

* (d1) `x + dec x ∈ Nrm` for every `x`,
* (d2) `dec (x + c) = dec x` for `c ∈ Nrm` (the decoder depends on the syndrome only),
* (d3) `dec e = e` when `e` has at most `t` nonzero coordinates,

a logical value `L` (an additive map on ALL patterns, whose kernel on `Nrm` is `Stb`) and a
logical representative `lrep ∈ Nrm` with `L lrep = 1` (used for logical corrections).

`dec_split` is the only place where (d2) and (d3) are combined: if `x = e + c` with `c ∈ Nrm`
and `e` of weight `≤ t`, then `dec x = e`.

The Steane code (`Steane.code`): `Nrm` = the [7,4] Hamming code (kernel of the syndrome map),
`Stb` = its even-weight subcode (= the dual [7,3] simplex code), `L` = parity of all seven
bits, `lrep` = all ones, `dec` = syndrome lookup, `t = 1`. (d1)-(d3) are proved below.
-/
import Mathlib

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace Pattern

/-! ## Characteristic two -/

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma pi_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  funext i; exact z2_add_self (x i)

lemma pi_add_self_left {α : Type*} (x y : α → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, pi_add_self, zero_add]

lemma z2_add_self_left (x y : ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, z2_add_self, zero_add]

/-- normalizes sums of patterns (or bits) in characteristic two: AC-normal form, then
`x + x = 0` -/
macro "c2" : tactic => `(tactic| simp only [add_assoc, add_comm, add_left_comm,
  Pattern.pi_add_self, Pattern.pi_add_self_left, Pattern.z2_add_self,
  Pattern.z2_add_self_left, add_zero, zero_add])

/-! ## Support and weight -/

variable {I : Type*} [Fintype I]

/-- the support of a pattern -/
def supp (x : I → ZMod 2) : Finset I := univ.filter (fun i => x i ≠ 0)

/-- the weight of a pattern -/
def wt (x : I → ZMod 2) : ℕ := (supp x).card

lemma mem_supp {x : I → ZMod 2} {i : I} : i ∈ supp x ↔ x i ≠ 0 := by
  unfold supp; simp

/-- a pattern whose nonzero coordinates lie in `A` has weight at most `|A|` -/
lemma wt_le_of_sub {x : I → ZMod 2} {A : Finset I} (h : ∀ i, x i ≠ 0 → i ∈ A) :
    wt x ≤ A.card :=
  Finset.card_le_card fun i hi => h i (mem_supp.mp hi)

lemma add_ne_zero_or {α : Type*} {x y : α → ZMod 2} {i : α} (h : (x + y) i ≠ 0) :
    x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by simp [hc.1, hc.2])

/-- multiplication of a pattern by a bit -/
def bmul {α : Type*} (a : ZMod 2) (v : α → ZMod 2) : α → ZMod 2 := fun i => a * v i

lemma bmul_mem {α : Type*} {N : AddSubgroup (α → ZMod 2)} (a : ZMod 2) {v : α → ZMod 2}
    (hv : v ∈ N) : bmul a v ∈ N := by
  rcases z2_cases a with h | h
  · have : bmul a v = 0 := by funext i; simp [bmul, h]
    rw [this]; exact N.zero_mem
  · have : bmul a v = v := by funext i; simp [bmul, h]
    rw [this]; exact hv

lemma map_bmul {α : Type*} (L : (α → ZMod 2) →+ ZMod 2) (a : ZMod 2) (v : α → ZMod 2) :
    L (bmul a v) = a * L v := by
  rcases z2_cases a with h | h
  · have : bmul a v = 0 := by funext i; simp [bmul, h]
    rw [this, h]; simp
  · have : bmul a v = v := by funext i; simp [bmul, h]
    rw [this, h]; simp

/-! ## Codes -/

/-- A code for one Pauli sector, with a decoder and a logical value. -/
structure Code (I : Type*) [Fintype I] where
  Nrm : AddSubgroup (I → ZMod 2)
  Stb : AddSubgroup (I → ZMod 2)
  stb_le : Stb ≤ Nrm
  t : ℕ
  dec : (I → ZMod 2) → (I → ZMod 2)
  L : (I → ZMod 2) →+ ZMod 2
  lrep : I → ZMod 2
  d1 : ∀ x, x + dec x ∈ Nrm
  d2 : ∀ x c, c ∈ Nrm → dec (x + c) = dec x
  d3 : ∀ e, wt e ≤ t → dec e = e
  L_ker : ∀ c ∈ Nrm, (L c = 0 ↔ c ∈ Stb)
  lrep_mem : lrep ∈ Nrm
  lrep_L : L lrep = 1

namespace Code

variable (K : Code I)

/-- **Decoding a split pattern.** If `x = e + c` with `c ∈ Nrm` and `wt e ≤ t`, then
`dec x = e`. -/
theorem dec_split {x e c : I → ZMod 2} (hx : x = e + c) (hc : c ∈ K.Nrm) (he : wt e ≤ K.t) :
    K.dec x = e := by
  rw [hx, K.d2 e c hc, K.d3 e he]

lemma L_stb {c : I → ZMod 2} (hc : c ∈ K.Stb) : K.L c = 0 :=
  (K.L_ker c (K.stb_le hc)).mpr hc

/-- the classical logical error of a decoded pattern -/
def lbit (x : I → ZMod 2) : ZMod 2 := K.L (x + K.dec x)

end Code

/-- A trivial code on any coordinate set: everything is normalizer, nothing is decoded,
radius `0`. Used as the outer code of a single-level program (`Cc = Unit`). It has no
logical representative in general, so it takes one as an argument. -/
def trivialCode (I : Type*) [Fintype I] (lr : I → ZMod 2) (L : (I → ZMod 2) →+ ZMod 2)
    (hL : L lr = 1) : Code I where
  Nrm := ⊤
  Stb := L.ker
  stb_le := le_top
  t := 0
  dec := fun _ => 0
  L := L
  lrep := lr
  d1 := fun _ => AddSubgroup.mem_top _
  d2 := fun _ _ _ => rfl
  d3 := fun e he => by
    have : supp e = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp he)
    funext i
    by_contra h
    have : i ∈ supp e := mem_supp.mpr (Ne.symm h)
    simp_all
  L_ker := fun c _ => (AddMonoidHom.mem_ker).symm
  lrep_mem := AddSubgroup.mem_top _
  lrep_L := hL

/-! ## The Steane code -/

namespace Steane

/-- the syndrome: rows are the binary digits of `i + 1` -/
def synF (x : Fin 7 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![x 0 + x 2 + x 4 + x 6, x 1 + x 2 + x 5 + x 6, x 3 + x 4 + x 5 + x 6]

def syn : (Fin 7 → ZMod 2) →+ (Fin 3 → ZMod 2) where
  toFun := synF
  map_zero' := by funext j; fin_cases j <;> simp [synF]
  map_add' := fun x y => by funext j; fin_cases j <;> simp [synF] <;> ring

/-- parity of all seven bits -/
def par : (Fin 7 → ZMod 2) →+ ZMod 2 where
  toFun := fun x => x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6
  map_zero' := by simp
  map_add' := fun x y => by simp; ring

/-- the Hamming code -/
def Nrm : AddSubgroup (Fin 7 → ZMod 2) := syn.ker
/-- its even-weight subcode (the dual simplex code) -/
def Stb : AddSubgroup (Fin 7 → ZMod 2) := (syn.prod par).ker

lemma mem_Nrm {x : Fin 7 → ZMod 2} : x ∈ Nrm ↔ syn x = 0 := AddMonoidHom.mem_ker
lemma mem_Stb {x : Fin 7 → ZMod 2} : x ∈ Stb ↔ syn x = 0 ∧ par x = 0 := by
  unfold Stb; rw [AddMonoidHom.mem_ker]; simp [Prod.ext_iff]

/-- the number `1..7` (or `0`) a syndrome stands for -/
def num (σ : Fin 3 → ZMod 2) : ℕ := (σ 0).val + 2 * (σ 1).val + 4 * (σ 2).val

/-- syndrome lookup table -/
def tab (σ : Fin 3 → ZMod 2) : Fin 7 → ZMod 2 := fun i => if i.val + 1 = num σ then 1 else 0

/-- the lookup decoder -/
def dec (x : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 := tab (syn x)

lemma syn_tab3 : ∀ a b c : ZMod 2, syn (tab ![a, b, c]) = ![a, b, c] := by decide

lemma syn_tab (σ : Fin 3 → ZMod 2) : syn (tab σ) = σ := by
  have hσ : σ = ![σ 0, σ 1, σ 2] := by funext j; fin_cases j <;> rfl
  rw [hσ]; exact syn_tab3 _ _ _

lemma tab_single : ∀ i : Fin 7, tab (syn (Pi.single i 1)) = Pi.single i 1 := by decide

lemma tab_zero : tab (syn 0) = 0 := by decide

lemma d1 (x : Fin 7 → ZMod 2) : x + dec x ∈ Nrm := by
  rw [mem_Nrm, map_add]; unfold dec; rw [syn_tab]; exact pi_add_self _

lemma d2 (x c : Fin 7 → ZMod 2) (hc : c ∈ Nrm) : dec (x + c) = dec x := by
  unfold dec; rw [map_add, mem_Nrm.mp hc, add_zero]

/-- a pattern of weight at most one is zero or a single bit -/
lemma wt_le_one {e : Fin 7 → ZMod 2} (h : wt e ≤ 1) : e = 0 ∨ ∃ i, e = Pi.single i 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · left
    have : supp e = ∅ := Finset.card_eq_zero.mp h0
    funext i
    by_contra hne
    have : i ∈ supp e := mem_supp.mpr hne
    simp_all
  · right
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      have : j ∈ supp e := by rw [hi]; exact Finset.mem_singleton_self j
      have h' := mem_supp.mp this
      rcases z2_cases (e j) with h0 | h1
      · exact absurd h0 h'
      · simp [h1]
    · have : j ∉ supp e := by rw [hi]; simpa using hj
      have h' : e j = 0 := by
        by_contra hne; exact this (mem_supp.mpr hne)
      simp [h', hj]

lemma d3 (e : Fin 7 → ZMod 2) (he : wt e ≤ 1) : dec e = e := by
  rcases wt_le_one he with h | ⟨i, h⟩
  · subst h; exact tab_zero
  · subst h; exact tab_single i

lemma ones_syn : syn (fun _ => 1) = 0 := by decide
lemma ones_par : par (fun _ => 1) = 1 := by decide

/-- **The Steane code**, one sector (the same for X and Z). -/
def code : Code (Fin 7) where
  Nrm := Nrm
  Stb := Stb
  stb_le := fun x hx => mem_Nrm.mpr (mem_Stb.mp hx).1
  t := 1
  dec := dec
  L := par
  lrep := fun _ => 1
  d1 := d1
  d2 := d2
  d3 := d3
  L_ker := fun c hc => by rw [mem_Stb]; exact ⟨fun h => ⟨mem_Nrm.mp hc, h⟩, fun h => h.2⟩
  lrep_mem := mem_Nrm.mpr ones_syn
  lrep_L := ones_par

/-- sanity: the three rows of the parity-check matrix are in `Stb` (so `Stb` contains the
dual code). -/
lemma rows_Stb : (![0, 0, 0, 1, 1, 1, 1] : Fin 7 → ZMod 2) ∈ Stb ∧
    (![0, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) ∈ Stb ∧
    (![1, 0, 1, 0, 1, 0, 1] : Fin 7 → ZMod 2) ∈ Stb := by
  simp only [mem_Stb]; decide

end Steane

end Pattern

#print axioms Pattern.Code.dec_split
#print axioms Pattern.Steane.code
#print axioms Pattern.Steane.d3

end FTQC
