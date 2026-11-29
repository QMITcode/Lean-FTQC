/-
# Pauli operators and their propagation through the ideal operations

`pop a b = X^a Z^b`: `(pop a b ψ)(x, e) = (-1)^{b·(x+a)} ψ(x + a, e)`.

* `sgn_add`, `dot_*`: the sign character and the dot product.
* `pop_pop`: `X^a Z^b X^a' Z^b' = (-1)^{b·a'} X^{a+a'} Z^{b+b'}`.
* `act_pop`: every ideal operation conjugates a Pauli to a Pauli with an explicit sign:
  `op.act (pop a b ψ) = sgn (op.sg a b) • pop (op.fx a b) (op.fz a b) (op.act ψ)`.
  For `cx c t`: X spreads from control to target, Z from target to control, no sign. For the
  Hadamard (`prepX`, `measX`): X and Z swap on the qubit, sign `(-1)^{a_q b_q}`.
-/
import Mathlib
import FTQC.Quantum.Defs

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {E : Type*}

/-! ## Bits, signs, dot products -/

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma z2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [sgn] ; decide

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases z2_cases a with rfl | rfl <;> simp

lemma sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := by
  rcases z2_cases a with rfl | rfl <;> simp

lemma sgn_eq_one_iff (a : ZMod 2) : sgn a = 1 ↔ a = 0 := by
  rcases z2_cases a with rfl | rfl <;> simp
  norm_num

lemma dot_add_right (u v w : Pat n) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (u v w : Pat n) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_comm (u v : Pat n) : dot u v = dot v u := by
  simp [dot, mul_comm]

@[simp] lemma dot_zero_right (u : Pat n) : dot u 0 = 0 := by simp [dot]
@[simp] lemma dot_zero_left (u : Pat n) : dot 0 u = 0 := by simp [dot]

lemma dot_single_right (u : Pat n) (q : Fin n) : dot u (single q) = u q := by
  simp [dot, single, Pi.single_apply]

lemma dot_single_left (u : Pat n) (q : Fin n) : dot (single q) u = u q := by
  rw [dot_comm, dot_single_right]

lemma dot_smul_right (u v : Pat n) (c : ZMod 2) : dot u (c • v) = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma dot_smul_left (u v : Pat n) (c : ZMod 2) : dot (c • u) v = c * dot u v := by
  rw [dot_comm, dot_smul_right, dot_comm]

lemma pat_add_self (x : Pat n) : x + x = 0 := by
  funext i; exact z2_add_self (x i)

lemma z2_neg (a : ZMod 2) : -a = a := by
  revert a; decide

lemma pat_sub (x y : Pat n) : x - y = x + y := by
  funext i; simp [sub_eq_add_neg]

/-! ## Pauli operators -/

/-- `X^a Z^b` -/
def pop (a b : Pat n) (ψ : Vec n E) : Vec n E :=
  fun x e => sgn (dot b (x + a)) * ψ (x + a) e

lemma pop_zero (ψ : Vec n E) : pop 0 0 ψ = ψ := by
  funext x e; simp [pop]

lemma pop_smul (a b : Pat n) (c : ℂ) (ψ : Vec n E) : pop a b (c • ψ) = c • pop a b ψ := by
  funext x e; simp [pop]; ring

lemma pop_pop (a b a' b' : Pat n) (ψ : Vec n E) :
    pop a b (pop a' b' ψ) = sgn (dot b a') • pop (a + a') (b + b') ψ := by
  funext x e
  simp only [pop, Pi.smul_apply, smul_eq_mul]
  have h1 : x + a + a' = x + (a + a') := by abel
  rw [← h1, dot_add_left, dot_add_right b (x + a) a', sgn_add, sgn_add]
  have := sgn_mul_self (dot b a')
  linear_combination (-(sgn (dot b (x + a)) * sgn (dot b' (x + a + a')) * ψ (x + a + a') e)) * this

/-! ## Conjugation by the ideal operations -/

lemma cxmap_add (c t : Fin n) (x y : Pat n) : cxmap c t (x + y) = cxmap c t x + cxmap c t y := by
  funext i; simp [cxmap, add_smul]; abel

lemma cxmap_cxmap (c t : Fin n) (h : c ≠ t) (x : Pat n) : cxmap c t (cxmap c t x) = x := by
  funext i
  simp only [cxmap, Pi.add_apply, Pi.smul_apply, single, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = t
  · subst hi; simp [h]; rw [add_assoc, z2_add_self, add_zero]
  · simp [hi]

/-- the X part after an operation -/
def Op.fx : Op n → Pat n → Pat n → Pat n
  | .cx c t, a, _ => a + a c • single t
  | .prepX q, a, b => Function.update a q (b q)
  | .measX q, a, b => Function.update a q (b q)
  | _, a, _ => a

/-- the Z part after an operation -/
def Op.fz : Op n → Pat n → Pat n → Pat n
  | .cx c t, _, b => b + b t • single c
  | .prepX q, a, b => Function.update b q (a q)
  | .measX q, a, b => Function.update b q (a q)
  | _, _, b => b

/-- the sign of the conjugation -/
def Op.sg : Op n → Pat n → Pat n → ZMod 2
  | .prepX q, a, b => a q * b q
  | .measX q, a, b => a q * b q
  | _, _, _ => 0

lemma dot_cxmap (c t : Fin n) (b y : Pat n) :
    dot b (cxmap c t y) = dot (b + b t • single c) y := by
  simp only [cxmap, dot_add_right, dot_smul_right, dot_single_right, dot_add_left,
    dot_smul_left, dot_single_left]
  ring

lemma act_pop_cx (c t : Fin n) (hct : c ≠ t) (a b : Pat n) (ψ : Vec n E) :
    (Op.cx c t).act (pop a b ψ) =
      pop (a + a c • single t) (b + b t • single c) ((Op.cx c t).act ψ) := by
  funext x e
  simp only [Op.act, pop]
  have ha : cxmap c t (a + a c • single t) = a := by
    have : a + a c • single t = cxmap c t a := rfl
    rw [this, cxmap_cxmap c t hct]
  have hx : cxmap c t x + a = cxmap c t (x + (a + a c • single t)) := by
    rw [cxmap_add, ha]
  rw [hx, dot_cxmap]

/-- `Function.update` as an addition -/
lemma update_eq_add (x : Pat n) (q : Fin n) (v : ZMod 2) :
    Function.update x q v = x + (v - x q) • single q := by
  funext i
  by_cases hi : i = q
  · subst hi; simp [single]
  · simp [single, hi]

lemma hadamard_pop (q : Fin n) (a b : Pat n) (ψ : Vec n E) :
    hadamard q (pop a b ψ) =
      sgn (a q * b q) • pop (Function.update a q (b q)) (Function.update b q (a q))
        (hadamard q ψ) := by
  funext x e
  simp only [hadamard, pop, Pi.smul_apply, smul_eq_mul]
  -- write everything with `x̂ = update x q 0` and the bits at `q`
  set x0 := Function.update x q 0 with hx0
  have hupd : ∀ (y : Pat n) (v : ZMod 2), Function.update y q v = Function.update x0 q v + 0 →
      True := fun _ _ _ => trivial
  clear hupd
  -- the four basis points
  have key : ∀ (u : Pat n) (v w : ZMod 2),
      Function.update (u + Function.update a q w) q v = Function.update u q v +
        Function.update a q 0 := by
    intro u v w
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  -- reduce `x + a'` updated at q and `update x q v + a`
  have ea : ∀ v : ZMod 2, Function.update x q v + a =
      Function.update (Function.update x q 0 + Function.update a q 0) q (v + a q) := by
    intro v; funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have eb : ∀ v : ZMod 2, Function.update (x + Function.update a q (b q)) q v =
      Function.update (Function.update x q 0 + Function.update a q 0) q v := by
    intro v; funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [ea 0, ea 1, eb 0, eb 1]
  set y := Function.update x q 0 + Function.update a q 0 with hy
  -- dot products split at q
  have dsplit : ∀ (u : Pat n) (v : ZMod 2), dot u (Function.update y q v) =
      dot (Function.update u q 0) y + u q * v := by
    intro u v
    have hyq : y q = 0 := by simp [hy]
    rw [update_eq_add y q v, dot_add_right, dot_smul_right, dot_single_right, hyq, sub_zero,
      update_eq_add u q 0, dot_add_left, dot_smul_left, dot_single_left, hyq]
    ring
  have dxa : dot (Function.update b q (a q)) (x + Function.update a q (b q)) =
      dot (Function.update b q 0) y + a q * (x q + b q) := by
    have : x + Function.update a q (b q) = Function.update y q (x q + b q) := by
      funext i
      by_cases hi : i = q
      · subst hi; simp [hy]
      · simp [hy, Function.update_of_ne hi]
    rw [this, dsplit, Function.update_idem, Function.update_self]
  rw [dsplit, dsplit, dxa]
  have hxq : (x + Function.update a q (b q)) q = x q + b q := by simp
  rw [hxq]
  -- now a finite case analysis on the bits
  generalize dot (Function.update b q 0) y = D
  generalize hA : ψ (Function.update y q (0 + a q)) e = P0
  generalize hB : ψ (Function.update y q (1 + a q)) e = P1
  generalize hC : ψ (Function.update y q 0) e = Q0
  generalize hD : ψ (Function.update y q 1) e = Q1
  have h00 : (0 : ZMod 2) + 0 = 0 := by decide
  have h10 : (1 : ZMod 2) + 0 = 1 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2_cases (a q) with h1 | h1
  · rw [h1, h00] at hA; rw [h1, h10] at hB; rw [h1]
    subst hA hB
    rcases z2_cases (b q) with h2 | h2 <;> rw [h2] <;>
    rcases z2_cases (x q) with h3 | h3 <;> rw [h3] <;> simp [hC, hD, sgn_add] <;> ring
  · rw [h1, h01] at hA; rw [h1, h11] at hB; rw [h1]
    rw [hD] at hA; rw [hC] at hB; subst hA hB
    rcases z2_cases (b q) with h2 | h2 <;> rw [h2] <;>
    rcases z2_cases (x q) with h3 | h3 <;> rw [h3] <;> simp [sgn_add] <;> ring

lemma act_pop (op : Op n) (hop : ∀ c t, op = .cx c t → c ≠ t) (a b : Pat n) (ψ : Vec n E) :
    op.act (pop a b ψ) = sgn (op.sg a b) • pop (op.fx a b) (op.fz a b) (op.act ψ) := by
  cases op with
  | prepZ q => simp [Op.act, Op.sg, Op.fx, Op.fz]
  | prepX q => simp only [Op.act, Op.sg, Op.fx, Op.fz]; exact hadamard_pop q a b ψ
  | cx c t => simp only [Op.act, Op.sg, Op.fx, Op.fz, sgn_zero, one_smul]
              exact act_pop_cx c t (hop c t rfl) a b ψ
  | idle q => simp [Op.act, Op.sg, Op.fx, Op.fz]
  | measZ q => simp [Op.act, Op.sg, Op.fx, Op.fz]
  | measX q => simp only [Op.act, Op.sg, Op.fx, Op.fz]; exact hadamard_pop q a b ψ

lemma act_smul (op : Op n) (c : ℂ) (ψ : Vec n E) : op.act (c • ψ) = c • op.act ψ := by
  cases op <;> funext x e <;> simp [Op.act, hadamard] <;> ring

lemma act_add (op : Op n) (ψ φ : Vec n E) : op.act (ψ + φ) = op.act ψ + op.act φ := by
  cases op <;> funext x e <;> simp [Op.act, hadamard] <;> ring

end Q

end FTQC
