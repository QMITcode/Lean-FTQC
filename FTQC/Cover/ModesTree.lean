/-
Stage 5, T5: mode closed forms carried through the (shared, two-sector, per-node) tree.

A TRIPLE `(π, L, ℓ)` (rationals: what a program computes) consists of a junk weight `π`, a
finite list `L` of modes `(w, q)` for the OLD dirt, and a rate `ℓ` for the LATEST-step dirt.
It DOMINATES contract numbers `(π₀, μ₀)` if `π₀ ≤ π` and, for all disjoint `A, A'`,
`μ₀'(A, A') ≤ ∑_{(w,q) ∈ L} w q^{|A|} ℓ^{|A'|}` (primed: the value 1 at `(∅,∅)`, so the
weights sum to at least one, i.e. the zero mode is included).

`checkX` is one check of the checked sector in closed form: the partner's whole modes
`(w_j, q_j + ℓ_B)`, the partner's side `(y_j, r_j) = (w_j, q_j + ℓ_B + q_m)`, the junk weight
`π_A π_B + C(n, w_min) ∑ w_i y_j (q_i + ℓ_A + r_j)^{w_min}`, the inherited modes
`(w_i y_j, q_i r_j + ℓ_A)`, `(π_B w_i, q_i + ℓ_A)`, `(π_A y_j, r_j)`, NORMALIZED (lem:modes
(iii) or a zero mode) to total weight one, then all weights divided by `1 - ρ` and normalized
again; the fresh dirt becomes the new latest part with rate `q_g/(1-ρ)` (the fresh term is
divided by `1 - ρ` as well). `otherS` is the other sector. `triQ` iterates them over a tree;
`triQ_dom` proves that the set-indexed numbers `numsT` of the tree theorem (T1) are dominated
by the triples computed by `triQ`.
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

namespace ModesT

open CoverAlgebra FilterCalculus Stage3 Shared

/-- a list of modes `(weight, rate)` -/
abbrev ML := List (ℚ × ℚ)

/-- a triple `(π, old modes, latest rate)` -/
abbrev Tri := ℚ × ML × ℚ

def momQ (L : ML) (m : ℕ) : ℚ := (L.map (fun p => p.1 * p.2 ^ m)).sum

/-- the moment `∑ w q^m`, as a real number -/
noncomputable def mom (L : ML) (m : ℕ) : ℝ := ((momQ L m : ℚ) : ℝ)

def tw (L : ML) : ℚ := (L.map Prod.fst).sum

def ok (L : ML) : Prop := ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2

def shift (L : ML) (r : ℚ) : ML := L.map (fun p => (p.1, p.2 + r))

def scaleW (L : ML) (c : ℚ) : ML := L.map (fun p => (c * p.1, p.2))

def pmodes (f : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ) : ML → ML → ML
  | [], _ => []
  | a :: l, L2 => L2.map (f a) ++ pmodes f l L2

def addM (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1, a.2 + b.2)
def mulM (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1, a.2 * b.2)

/-- normalization: total weight `W ≥ 1` → `(w/W, W q)` and latest rate `W ℓ` (lem:modes
(iii)); `W < 1` → add the zero mode `(1 - W, 0)`. The result has total weight one. -/
def normT (L : ML) (l : ℚ) : ML × ℚ :=
  if 1 ≤ tw L then (L.map (fun p => (p.1 / tw L, tw L * p.2)), tw L * l)
  else ((1 - tw L, 0) :: L, l)

/-! ### Algebra of moments -/

lemma mom_nil (m : ℕ) : mom [] m = 0 := by simp [mom, momQ]

lemma mom_cons (p : ℚ × ℚ) (L : ML) (m : ℕ) :
    mom (p :: L) m = (p.1 : ℝ) * (p.2 : ℝ) ^ m + mom L m := by
  simp [mom, momQ]

lemma mom_append (L1 L2 : ML) (m : ℕ) : mom (L1 ++ L2) m = mom L1 m + mom L2 m := by
  simp [mom, momQ]

lemma mom_zero (L : ML) : mom L 0 = (tw L : ℝ) := by
  induction L with
  | nil => simp [mom, momQ, tw]
  | cons p L ih =>
    rw [mom_cons, ih]
    simp [tw]

lemma tw_cons (p : ℚ × ℚ) (L : ML) : tw (p :: L) = p.1 + tw L := by simp [tw]

lemma tw_cons' (w q : ℚ) (L : ML) : tw ((w, q) :: L) = w + tw L := by simp [tw]

lemma mom_cons' (w q : ℚ) (L : ML) (m : ℕ) :
    mom ((w, q) :: L) m = (w : ℝ) * (q : ℝ) ^ m + mom L m := mom_cons (w, q) L m

lemma ok_cons' {w q : ℚ} {L : ML} : ok ((w, q) :: L) ↔ (0 ≤ w ∧ 0 ≤ q) ∧ ok L := by
  simp [ok]

lemma ok_cons {p : ℚ × ℚ} {L : ML} : ok (p :: L) ↔ (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ ok L := by
  simp [ok]

lemma ok_append {L1 L2 : ML} (h1 : ok L1) (h2 : ok L2) : ok (L1 ++ L2) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact h1 p h
  · exact h2 p h

lemma mom_nonneg {L : ML} (h : ok L) (m : ℕ) : 0 ≤ mom L m := by
  induction L with
  | nil => simp [mom_nil]
  | cons p L ih =>
    rw [ok_cons] at h
    rw [mom_cons]
    have h1 : (0 : ℝ) ≤ p.1 := by exact_mod_cast h.1.1
    have h2 : (0 : ℝ) ≤ p.2 := by exact_mod_cast h.1.2
    exact add_nonneg (mul_nonneg h1 (pow_nonneg h2 _)) (ih h.2)

lemma tw_nonneg {L : ML} (h : ok L) : 0 ≤ tw L := by
  have := mom_nonneg h 0
  rw [mom_zero] at this
  exact_mod_cast this

lemma ok_shift {L : ML} (h : ok L) {r : ℚ} (hr : 0 ≤ r) : ok (shift L r) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(h q hq).1, add_nonneg (h q hq).2 hr⟩

lemma ok_scaleW {L : ML} (h : ok L) {c : ℚ} (hc : 0 ≤ c) : ok (scaleW L c) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨mul_nonneg hc (h q hq).1, (h q hq).2⟩

lemma ok_pmodes {f : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ}
    (hf : ∀ a b, (0 ≤ a.1 ∧ 0 ≤ a.2) → (0 ≤ b.1 ∧ 0 ≤ b.2) → 0 ≤ (f a b).1 ∧ 0 ≤ (f a b).2) :
    ∀ {L1 L2 : ML}, ok L1 → ok L2 → ok (pmodes f L1 L2) := by
  intro L1
  induction L1 with
  | nil => intro L2 _ _ p hp; simp [pmodes] at hp
  | cons a l ih =>
    intro L2 h1 h2
    rw [ok_cons] at h1
    refine ok_append (fun p hp => ?_) (ih h1.2 h2)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact hf a b h1.1 (h2 b hb)

lemma ok_addM {L1 L2 : ML} (h1 : ok L1) (h2 : ok L2) : ok (pmodes addM L1 L2) :=
  ok_pmodes (fun _a _b ha hb => ⟨mul_nonneg ha.1 hb.1, add_nonneg ha.2 hb.2⟩) h1 h2

lemma ok_mulM {L1 L2 : ML} (h1 : ok L1) (h2 : ok L2) : ok (pmodes mulM L1 L2) :=
  ok_pmodes (fun _a _b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_nonneg ha.2 hb.2⟩) h1 h2

lemma tw_shift (L : ML) (r : ℚ) : tw (shift L r) = tw L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show tw ((p.1, p.2 + r) :: shift L r) = tw (p :: L)
    rw [tw_cons', tw_cons, ih]

lemma mom_scaleW (L : ML) (c : ℚ) (m : ℕ) : mom (scaleW L c) m = (c : ℝ) * mom L m := by
  induction L with
  | nil => simp [scaleW, mom_nil]
  | cons p L ih =>
    show mom ((c * p.1, p.2) :: scaleW L c) m = (c : ℝ) * mom (p :: L) m
    rw [mom_cons', mom_cons, ih]
    push_cast; ring

variable {C : Type*} [DecidableEq C]

/-- `∑_{A2 ⊆ A} a^{|A2|} b^{|A \ A2|} = (a + b)^{|A|}` -/
lemma powsum (a b : ℝ) (A : Finset C) :
    ∑ A2 ∈ A.powerset, a ^ A2.card * b ^ (A \ A2).card = (a + b) ^ A.card := by
  rw [← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_congr rfl fun A2 h => ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp h)]

/-- union with a single-rate process: `∑_{A2 ⊆ A} m_L(|A2|) r^{|A \ A2|} = m_{shift L r}(|A|)` -/
lemma sum_shift (L : ML) (r : ℚ) (A : Finset C) :
    ∑ A2 ∈ A.powerset, mom L A2.card * (r : ℝ) ^ (A \ A2).card = mom (shift L r) A.card := by
  induction L with
  | nil => simp [shift, mom_nil]
  | cons p L ih =>
    show _ = mom ((p.1, p.2 + r) :: shift L r) A.card
    rw [mom_cons']
    simp only [mom_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    push_cast
    rw [← powsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_pow_mom (a : ℚ × ℚ) (L2 : ML) (A : Finset C) :
    (a.1 : ℝ) * ∑ A2 ∈ A.powerset, (a.2 : ℝ) ^ A2.card * mom L2 (A \ A2).card =
      mom (L2.map (addM a)) A.card := by
  induction L2 with
  | nil => simp [mom_nil]
  | cons b L2 ih =>
    show _ = mom ((a.1 * b.1, a.2 + b.2) :: L2.map (addM a)) A.card
    rw [mom_cons', ← ih]
    simp only [mom_cons, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    push_cast
    rw [← powsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- union of two processes (lem:modes (i)): `∑_{A2 ⊆ A} m_1(|A2|) m_2(|A \ A2|) =
m_{pmodes addM}(|A|)` -/
lemma sum_union (L1 L2 : ML) (A : Finset C) :
    ∑ A2 ∈ A.powerset, mom L1 A2.card * mom L2 (A \ A2).card =
      mom (pmodes addM L1 L2) A.card := by
  induction L1 with
  | nil => simp [pmodes, mom_nil]
  | cons a l ih =>
    simp only [pmodes]
    rw [mom_append, ← ih, ← sum_pow_mom]
    simp only [mom_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma mom_map_mulM (a : ℚ × ℚ) (L2 : ML) (m : ℕ) :
    mom (L2.map (mulM a)) m = (a.1 : ℝ) * (a.2 : ℝ) ^ m * mom L2 m := by
  induction L2 with
  | nil => simp [mom_nil]
  | cons b L2 ih =>
    show mom ((a.1 * b.1, a.2 * b.2) :: L2.map (mulM a)) m = _
    rw [mom_cons', mom_cons, ih]
    push_cast; ring

/-- intersection on disjoint sources (lem:modes (ii)): `m_1(m) m_2(m) = m_{pmodes mulM}(m)` -/
lemma mom_mul (L1 L2 : ML) (m : ℕ) : mom L1 m * mom L2 m = mom (pmodes mulM L1 L2) m := by
  induction L1 with
  | nil => simp [pmodes, mom_nil]
  | cons a l ih =>
    simp only [pmodes]
    rw [mom_append, ← ih, mom_map_mulM, mom_cons]
    ring

/-! ### Normalization -/

lemma tw_div (L : ML) (W : ℚ) :
    tw (L.map (fun p => (p.1 / W, W * p.2))) = tw L / W := by
  induction L with
  | nil => simp [tw]
  | cons p L ih =>
    show tw ((p.1 / W, W * p.2) :: L.map _) = _
    rw [tw_cons', ih, tw_cons, add_div]

lemma normT_tw {L : ML} (_h : ok L) (l : ℚ) : tw (normT L l).1 = 1 := by
  unfold normT
  split_ifs with hW
  · show tw (L.map _) = 1
    rw [tw_div, div_self (by linarith : (0 : ℚ) < tw L).ne']
  · show tw ((1 - tw L, 0) :: L) = 1
    rw [tw_cons']; ring

lemma normT_ok {L : ML} (h : ok L) {l : ℚ} (hl : 0 ≤ l) :
    ok (normT L l).1 ∧ 0 ≤ (normT L l).2 := by
  unfold normT
  split_ifs with hW
  · refine ⟨fun p hp => ?_, mul_nonneg (by linarith) hl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨div_nonneg (h q hq).1 (by linarith), mul_nonneg (by linarith) (h q hq).2⟩
  · exact ⟨ok_cons'.mpr ⟨⟨by linarith, le_rfl⟩, h⟩, hl⟩

lemma mom_normMap (L : ML) (W : ℚ) (m : ℕ) :
    mom (L.map (fun p => (p.1 / W, W * p.2))) m = (W : ℝ) ^ m * mom L m / W := by
  induction L with
  | nil => simp [mom_nil]
  | cons p L ih =>
    show mom ((p.1 / W, W * p.2) :: L.map _) m = _
    rw [mom_cons', mom_cons, ih]
    push_cast
    ring

/-- the normalized triple dominates the original one on every `(m, m') ≠ (0, 0)` -/
lemma normT_dom {L : ML} (h : ok L) {l : ℚ} (hl : 0 ≤ l) {m m' : ℕ} (hmm : 1 ≤ m + m') :
    mom L m * (l : ℝ) ^ m' ≤ mom (normT L l).1 m * ((normT L l).2 : ℝ) ^ m' := by
  have hX : 0 ≤ mom L m * (l : ℝ) ^ m' :=
    mul_nonneg (mom_nonneg h m) (pow_nonneg (by exact_mod_cast hl) _)
  unfold normT
  split_ifs with hW
  · show _ ≤ mom (L.map (fun p => (p.1 / tw L, tw L * p.2))) m * ((tw L * l : ℚ) : ℝ) ^ m'
    rw [mom_normMap]
    have hW' : (1 : ℝ) ≤ tw L := by exact_mod_cast hW
    have hW0 : (tw L : ℝ) ≠ 0 := by linarith
    obtain ⟨k, hk⟩ : ∃ k, m + m' = k + 1 := ⟨m + m' - 1, by omega⟩
    have hp : (tw L : ℝ) ^ m * (tw L : ℝ) ^ m' = (tw L : ℝ) ^ k * tw L := by
      rw [← pow_add, hk, pow_succ]
    have e : (tw L : ℝ) ^ m * mom L m / tw L * ((tw L * l : ℚ) : ℝ) ^ m' =
        (tw L : ℝ) ^ k * (mom L m * (l : ℝ) ^ m') := by
      push_cast
      rw [mul_pow, show (tw L : ℝ) ^ m * mom L m / tw L * ((tw L : ℝ) ^ m' * (l : ℝ) ^ m') =
        ((tw L : ℝ) ^ m * (tw L : ℝ) ^ m') / tw L * (mom L m * (l : ℝ) ^ m') by ring, hp,
        mul_div_assoc, div_self hW0, mul_one]
    rw [e]
    exact le_mul_of_one_le_left hX (one_le_pow₀ hW')
  · show _ ≤ mom ((1 - tw L, 0) :: L) m * (l : ℝ) ^ m'
    rw [mom_cons', add_mul]
    have h1 : (0 : ℝ) ≤ ((1 - tw L : ℚ) : ℝ) := by
      have : tw L < 1 := lt_of_not_ge hW
      exact_mod_cast (by linarith : (0 : ℚ) ≤ 1 - tw L)
    have h2 : (0 : ℝ) ≤ ((1 - tw L : ℚ) : ℝ) * ((0 : ℚ) : ℝ) ^ m * (l : ℝ) ^ m' :=
      mul_nonneg (mul_nonneg h1 (pow_nonneg (by simp) _)) (pow_nonneg (by exact_mod_cast hl) _)
    linarith

lemma normT_dom1 {L : ML} (h : ok L) {m : ℕ} (hm : 1 ≤ m) : mom L m ≤ mom (normT L 0).1 m := by
  have := normT_dom h le_rfl (m := m) (m' := 0) (by omega)
  simpa using this

/-! ### Domination -/

/-- `(π₀, μ₀)` is dominated by the triple `T` -/
def Dom (pi0 : ℝ) (mu0 : Finset C → Finset C → ℝ) (T : Tri) : Prop :=
  pi0 ≤ T.1 ∧ ∀ A A' : Finset C, Disjoint A A' →
    prime2 mu0 A A' ≤ mom T.2.1 A.card * (T.2.2 : ℝ) ^ A'.card

/-- a valid triple: nonnegative, total weight at least one -/
def TriOK (T : Tri) : Prop := 0 ≤ T.1 ∧ ok T.2.1 ∧ 0 ≤ T.2.2 ∧ 1 ≤ tw T.2.1

/-- whole dirt `old ∪ last`: modes `(w, q + ℓ)` -/
lemma whole_le {pi0 : ℝ} {mu0 : Finset C → Finset C → ℝ} {T : Tri} (h : Dom pi0 mu0 T)
    (A : Finset C) : wholeMu mu0 A ≤ mom (shift T.2.1 T.2.2) A.card := by
  unfold wholeMu
  rw [← sum_shift]
  exact Finset.sum_le_sum fun A2 _ => h.2 A2 (A \ A2) Finset.disjoint_sdiff

lemma one_le_mom0 {T : Tri} (hT : TriOK T) (r : ℚ) : (1 : ℝ) ≤ mom (shift T.2.1 r) 0 := by
  rw [mom_zero, tw_shift]; exact_mod_cast hT.2.2.2

lemma one_le_shift2 {T : Tri} (hT : TriOK T) (r r' : ℚ) :
    (1 : ℝ) ≤ mom (shift (shift T.2.1 r) r') 0 := by
  rw [mom_zero, tw_shift, tw_shift]; exact_mod_cast hT.2.2.2

section Check

variable [Fintype C]

def wholeL (T : Tri) : ML := shift T.2.1 T.2.2

/-- the partner's side `D_B ∪ M`: `(w_j, q_j + ℓ_B + q_m)` -/
def Yl (qm : ℚ) (b : Tri) : ML := shift (wholeL b) qm

/-- `ρ = π_A + π_B + n ∑ w_i (q_i + ℓ_A) + n ∑ w_j (q_j + ℓ_B) + ρ_step` -/
def rhoQ (n : ℕ) (rs : ℚ) (a b : Tri) : ℚ :=
  a.1 + b.1 + n * momQ (wholeL a) 1 + n * momQ (wholeL b) 1 + rs

/-- junk of one attempt: `π_A π_B + C(n, w_min) ∑ w_i y_j (q_i + ℓ_A + r_j)^{w_min}` -/
def junkQ (n wmin : ℕ) (qm : ℚ) (a b : Tri) : ℚ :=
  a.1 * b.1 + (n.choose wmin : ℚ) * momQ (pmodes addM (wholeL a) (Yl qm b)) wmin

/-- inherited modes `(w_i y_j, q_i r_j + ℓ_A)`, `(π_B w_i, q_i + ℓ_A)`, `(π_A y_j, r_j)` -/
def inhL (qm : ℚ) (a b : Tri) : ML :=
  shift (pmodes mulM a.2.1 (Yl qm b)) a.2.2 ++ scaleW (wholeL a) b.1 ++ scaleW (Yl qm b) a.1

/-- one check, checked sector, in closed form -/
def checkX (n : ℕ) (np : Params) (qm qg rs : ℚ) (a b : Tri) : Tri :=
  let rho := rhoQ n rs a b
  let o := normT (scaleW (normT (inhL qm a b) 0).1 (1 / (1 - rho))) qg
  (junkQ n np.wmin qm a b / (1 - rho) + rho ^ np.K, o.1, o.2)

/-- one check, other sector (`ρ` from the checked sector) -/
def otherS (np : Params) (qg rho : ℚ) (a b : Tri) : Tri :=
  let o := normT (scaleW (pmodes addM (wholeL a) (wholeL b)) (1 / (1 - rho))) qg
  ((a.1 + b.1) / (1 - rho) + rho ^ np.K, o.1, o.2)

lemma checkX_eq (n : ℕ) (np : Params) (qm qg rs : ℚ) (a b : Tri) :
    checkX n np qm qg rs a b =
      (junkQ n np.wmin qm a b / (1 - rhoQ n rs a b) + rhoQ n rs a b ^ np.K,
       (normT (scaleW (normT (inhL qm a b) 0).1 (1 / (1 - rhoQ n rs a b))) qg).1,
       (normT (scaleW (normT (inhL qm a b) 0).1 (1 / (1 - rhoQ n rs a b))) qg).2) := rfl

lemma otherS_eq (np : Params) (qg rho : ℚ) (a b : Tri) :
    otherS np qg rho a b =
      ((a.1 + b.1) / (1 - rho) + rho ^ np.K,
       (normT (scaleW (pmodes addM (wholeL a) (wholeL b)) (1 / (1 - rho))) qg).1,
       (normT (scaleW (pmodes addM (wholeL a) (wholeL b)) (1 / (1 - rho))) qg).2) := rfl

variable {piA piB : ℝ} {muA muB : Finset C → Finset C → ℝ} {a b : Tri}

lemma muYs_le (hB : Dom piB muB b) (hb : TriOK b) {qm : ℚ} (hqm : 0 ≤ qm) (A : Finset C) :
    muYs muB qm A ≤ mom (Yl qm b) A.card := by
  unfold muYs muYn Yl
  rw [← sum_shift]
  refine Finset.sum_le_sum fun A2 _ => mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (by exact_mod_cast hqm) _)
  unfold prime
  split_ifs with h0
  · rw [h0, Finset.card_empty]; exact one_le_mom0 hb _
  · exact whole_le hB A2

lemma muYs_empty (muB : Finset C → Finset C → ℝ) (qm : ℝ) : muYs muB qm ∅ = 1 := by
  simp [muYs, muYn, prime]

lemma primeYs_le (hB : Dom piB muB b) (hb : TriOK b) {qm : ℚ} (hqm : 0 ≤ qm) (A : Finset C) :
    prime (muYs muB qm) A ≤ mom (Yl qm b) A.card := by
  unfold prime
  split_ifs with h0
  · rw [h0, Finset.card_empty]; exact one_le_shift2 hb _ _
  · exact muYs_le hB hb hqm A

lemma rhoS_le (hA : Dom piA muA a) (hB : Dom piB muB b) (rs : ℚ) :
    rhoS piA piB muA muB rs ≤ (rhoQ (Fintype.card C) rs a b : ℝ) := by
  unfold rhoS rhoQ
  have h1 : ∑ c, wholeMu muA {c} ≤ (Fintype.card C : ℝ) * mom (wholeL a) 1 := by
    calc ∑ c, wholeMu muA {c} ≤ ∑ _c : C, mom (wholeL a) 1 :=
          Finset.sum_le_sum fun c _ => by simpa using whole_le hA {c}
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ c, wholeMu muB {c} ≤ (Fintype.card C : ℝ) * mom (wholeL b) 1 := by
    calc ∑ c, wholeMu muB {c} ≤ ∑ _c : C, mom (wholeL b) 1 :=
          Finset.sum_le_sum fun c _ => by simpa using whole_le hB {c}
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : ((a.1 + b.1 + (Fintype.card C : ℚ) * momQ (wholeL a) 1 +
      (Fintype.card C : ℚ) * momQ (wholeL b) 1 + rs : ℚ) : ℝ) =
      (a.1 : ℝ) + b.1 + (Fintype.card C : ℝ) * mom (wholeL a) 1 +
        (Fintype.card C : ℝ) * mom (wholeL b) 1 + rs := by
    simp [mom]
  rw [e]
  linarith [hA.1, hB.1]

lemma junkS_le (hA : Dom piA muA a) (hB : Dom piB muB b) (ha : TriOK a) (hb : TriOK b)
    (hpB : 0 ≤ piB) (hmB : ∀ A A', 0 ≤ muB A A') {qm : ℚ} (hqm : 0 ≤ qm) (wmin : ℕ) :
    junkS piA piB muA muB qm wmin ≤ (junkQ (Fintype.card C) wmin qm a b : ℝ) := by
  unfold junkS junkQ
  have hpa : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
  have hqm' : (0 : ℝ) ≤ qm := by exact_mod_cast hqm
  have hP : ∑ A0 ∈ powersetCard wmin (univ : Finset C), ∑ A2 ∈ A0.powerset,
      wholeMu muA A2 * prime (muYs muB qm) (A0 \ A2) ≤
      ∑ A0 ∈ powersetCard wmin (univ : Finset C),
        mom (pmodes addM (wholeL a) (Yl qm b)) A0.card := by
    refine Finset.sum_le_sum fun A0 _ => ?_
    rw [← sum_union]
    refine Finset.sum_le_sum fun A2 _ => mul_le_mul (whole_le hA A2)
      (primeYs_le hB hb hqm _) (prime_nonneg (muYs_nonneg hmB hqm') _)
      (mom_nonneg (ok_shift ha.2.1 ha.2.2.1) _)
  have hc : ∑ A0 ∈ powersetCard wmin (univ : Finset C),
      mom (pmodes addM (wholeL a) (Yl qm b)) A0.card =
      ((Fintype.card C).choose wmin : ℝ) * mom (pmodes addM (wholeL a) (Yl qm b)) wmin := by
    rw [Finset.sum_congr rfl fun A0 hA0 => by rw [(Finset.mem_powersetCard.mp hA0).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  have e : ((a.1 * b.1 + ((Fintype.card C).choose wmin : ℚ) *
      momQ (pmodes addM (wholeL a) (Yl qm b)) wmin : ℚ) : ℝ) =
      (a.1 : ℝ) * b.1 + ((Fintype.card C).choose wmin : ℝ) *
        mom (pmodes addM (wholeL a) (Yl qm b)) wmin := by
    simp [mom]
  rw [e]
  have hpp : piA * piB ≤ (a.1 : ℝ) * b.1 := mul_le_mul hA.1 hB.1 hpB hpa
  linarith

lemma inhS_le (hA : Dom piA muA a) (hB : Dom piB muB b) (ha : TriOK a) (hb : TriOK b)
    (hpB : 0 ≤ piB) (hmB : ∀ A A', 0 ≤ muB A A') {qm : ℚ} (hqm : 0 ≤ qm) {A1 : Finset C}
    (hne : A1.Nonempty) : inhS piA piB muA muB qm A1 ≤ mom (inhL qm a b) A1.card := by
  unfold inhS
  have hqm' : (0 : ℝ) ≤ qm := by exact_mod_cast hqm
  have hl : (0 : ℝ) ≤ a.2.2 := by exact_mod_cast ha.2.2.1
  have hz : ∀ A2 : Finset C, zbS piB muB qm A2 ≤ mom (Yl qm b) A2.card + b.1 := by
    intro A2
    unfold zbS
    have hb1 : (0 : ℝ) ≤ b.1 := by exact_mod_cast hb.1
    split_ifs with h0
    · rw [h0, Finset.card_empty]
      have : (1 : ℝ) ≤ mom (Yl qm b) 0 := one_le_shift2 hb b.2.2 qm
      linarith
    · linarith [muYs_le hB hb hqm A2, hB.1]
  have hz0 : ∀ A2 : Finset C, 0 ≤ zbS piB muB qm A2 := by
    intro A2; unfold zbS; split_ifs
    · exact zero_le_one
    · exact add_nonneg (muYs_nonneg hmB hqm' _) hpB
  have step : ∑ A2 ∈ A1.powerset, muA A2 (A1 \ A2) * zbS piB muB qm A2 ≤
      ∑ A2 ∈ A1.powerset, (mom a.2.1 A2.card * (a.2.2 : ℝ) ^ (A1 \ A2).card) *
        (mom (Yl qm b) A2.card + b.1) := by
    refine Finset.sum_le_sum fun A2 hA2 => mul_le_mul ?_ (hz A2) (hz0 A2)
      (mul_nonneg (mom_nonneg ha.2.1 _) (pow_nonneg hl _))
    have h := hA.2 A2 (A1 \ A2) Finset.disjoint_sdiff
    have hnb : ¬ (A2 = ∅ ∧ A1 \ A2 = ∅) := fun h' =>
      (Finset.nonempty_iff_ne_empty.mp (split_nonempty (Finset.mem_powerset.mp hA2) hne))
        (by rw [h'.2, h'.1, Finset.union_empty])
    unfold prime2 at h
    rw [if_neg hnb] at h
    exact h
  have step2 : piA * muYs muB qm A1 ≤ (a.1 : ℝ) * mom (Yl qm b) A1.card :=
    mul_le_mul hA.1 (muYs_le hB hb hqm A1) (muYs_nonneg hmB hqm' _)
      (by exact_mod_cast ha.1)
  have e : ∑ A2 ∈ A1.powerset, (mom a.2.1 A2.card * (a.2.2 : ℝ) ^ (A1 \ A2).card) *
      (mom (Yl qm b) A2.card + b.1) + (a.1 : ℝ) * mom (Yl qm b) A1.card =
      mom (inhL qm a b) A1.card := by
    have hm : ∀ A2 ∈ A1.powerset, mom a.2.1 A2.card * (a.2.2 : ℝ) ^ (A1 \ A2).card *
        mom (Yl qm b) A2.card = mom (pmodes mulM a.2.1 (Yl qm b)) A2.card *
        (a.2.2 : ℝ) ^ (A1 \ A2).card := fun A2 _ => by rw [← mom_mul]; ring
    unfold inhL wholeL
    rw [mom_append, mom_append, mom_scaleW, mom_scaleW, ← sum_shift, ← sum_shift,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun A2 h => by rw [mul_add, hm A2 h]; ring
  linarith

/-- ONE CHECK, CHECKED SECTOR: the set-indexed numbers of `check_contract2` are dominated by
the closed form `checkX`, and `ρ_S ≤ ρ_Q`. -/
theorem check_dom (np : Params) {qm qg rs : ℚ} (hA : Dom piA muA a) (hB : Dom piB muB b)
    (ha : TriOK a) (hb : TriOK b) (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muA A A')
    (hmB : ∀ A A', 0 ≤ muB A A') (hqm : 0 ≤ qm) (hqg : 0 ≤ qg) (hrs : 0 ≤ rs)
    (hrho : rhoQ (Fintype.card C) rs a b < 1) :
    rhoS piA piB muA muB rs ≤ (rhoQ (Fintype.card C) rs a b : ℝ) ∧
    Dom (junkS piA piB muA muB qm np.wmin / (1 - rhoS piA piB muA muB rs) +
        rhoS piA piB muA muB rs ^ np.K)
      (fun A A' => jointS piA piB muA muB qm qg A A' / (1 - rhoS piA piB muA muB rs))
      (checkX (Fintype.card C) np qm qg rs a b) ∧
    TriOK (checkX (Fintype.card C) np qm qg rs a b) := by
  rw [checkX_eq]
  have hR := rhoS_le hA hB rs
  have hR0 : 0 ≤ rhoS piA piB muA muB rs := rhoS_nonneg hpA hpB hmA hmB (by exact_mod_cast hrs)
  have hrho' : (rhoQ (Fintype.card C) rs a b : ℝ) < 1 := by exact_mod_cast hrho
  have hd1 : 0 < 1 - (rhoQ (Fintype.card C) rs a b : ℝ) := by linarith
  have hd2 : 1 - (rhoQ (Fintype.card C) rs a b : ℝ) ≤ 1 - rhoS piA piB muA muB rs := by linarith
  -- the normalized inherited modes and the output
  set Ln := (normT (inhL qm a b) 0).1 with hLn
  have okY : ok (Yl qm b) := ok_shift (ok_shift hb.2.1 hb.2.2.1) hqm
  have okInh : ok (inhL qm a b) := ok_append (ok_append (ok_shift (ok_mulM ha.2.1 okY)
    ha.2.2.1) (ok_scaleW (ok_shift ha.2.1 ha.2.2.1) hb.1)) (ok_scaleW okY ha.1)
  have okLn : ok Ln := (normT_ok okInh le_rfl).1
  have twLn : tw Ln = 1 := normT_tw okInh 0
  have hc0 : (0 : ℚ) ≤ 1 / (1 - rhoQ (Fintype.card C) rs a b) := by
    apply div_nonneg zero_le_one; linarith
  have okS : ok (scaleW Ln (1 / (1 - rhoQ (Fintype.card C) rs a b))) := ok_scaleW okLn hc0
  have hout := normT_ok okS hqg
  have twout := normT_tw okS qg
  refine ⟨hR, ⟨?_, fun A A' hAA => ?_⟩, ?_⟩
  · -- junk
    have hj := junkS_le hA hB ha hb hpB hmB hqm np.wmin
    have hj0 : 0 ≤ junkS piA piB muA muB qm np.wmin := by
      have := junkS_nonneg (qm := (qm : ℝ)) np.wmin hpA hpB hmA hmB (by exact_mod_cast hqm)
      exact this
    show _ ≤ ((junkQ (Fintype.card C) np.wmin qm a b / (1 - rhoQ (Fintype.card C) rs a b) +
      rhoQ (Fintype.card C) rs a b ^ np.K : ℚ) : ℝ)
    push_cast
    exact add_le_add (div_le_div₀ (by exact_mod_cast (le_trans hj0 hj)) hj hd1 hd2)
      (pow_le_pow_left₀ hR0 hR _)
  · -- joint moments
    show prime2 _ A A' ≤ mom (normT (scaleW Ln (1 / (1 - rhoQ (Fintype.card C) rs a b))) qg).1
      A.card * ((normT (scaleW Ln (1 / (1 - rhoQ (Fintype.card C) rs a b))) qg).2 : ℝ) ^ A'.card
    by_cases h0 : A = ∅ ∧ A' = ∅
    · obtain ⟨rfl, rfl⟩ := h0
      unfold prime2
      rw [if_pos ⟨rfl, rfl⟩, Finset.card_empty, pow_zero, mul_one, mom_zero, twout]
      simp
    · unfold prime2
      rw [if_neg h0]
      dsimp only
      unfold jointS
      have hI : prime (inhS piA piB muA muB qm) A ≤ mom Ln A.card := by
        unfold prime
        split_ifs with hA0
        · rw [hA0, Finset.card_empty, mom_zero, twLn]; simp
        · exact (inhS_le hA hB ha hb hpB hmB hqm (Finset.nonempty_iff_ne_empty.mpr hA0)).trans
            (normT_dom1 okInh (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)))
      have hI0 : 0 ≤ prime (inhS piA piB muA muB qm) A :=
        prime_nonneg (inhS_nonneg hpA hpB hmA hmB (by exact_mod_cast hqm)) A
      have hg : (0 : ℝ) ≤ (qg : ℝ) ^ A'.card := pow_nonneg (by exact_mod_cast hqg) _
      calc prime (inhS piA piB muA muB qm) A * (qg : ℝ) ^ A'.card /
            (1 - rhoS piA piB muA muB rs)
          ≤ mom Ln A.card * (qg : ℝ) ^ A'.card / (1 - (rhoQ (Fintype.card C) rs a b : ℝ)) :=
            div_le_div₀ (mul_nonneg (mom_nonneg okLn _) hg) (mul_le_mul_of_nonneg_right hI hg)
              hd1 hd2
        _ = mom (scaleW Ln (1 / (1 - rhoQ (Fintype.card C) rs a b))) A.card *
            (qg : ℝ) ^ A'.card := by
            rw [mom_scaleW]; push_cast; ring
        _ ≤ _ := by
            apply normT_dom okS hqg
            by_contra hc
            apply h0
            exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  · -- validity of the output
    refine ⟨?_, hout.1, hout.2, le_of_eq twout.symm⟩
    show (0 : ℚ) ≤ junkQ (Fintype.card C) np.wmin qm a b / (1 - rhoQ (Fintype.card C) rs a b) +
      rhoQ (Fintype.card C) rs a b ^ np.K
    have hj := junkS_le hA hB ha hb hpB hmB hqm np.wmin
    have hj0 := junkS_nonneg (qm := (qm : ℝ)) np.wmin hpA hpB hmA hmB (by exact_mod_cast hqm)
    have hjq : (0 : ℚ) ≤ junkQ (Fintype.card C) np.wmin qm a b := by exact_mod_cast hj0.trans hj
    have hrq : (0 : ℚ) ≤ rhoQ (Fintype.card C) rs a b := by exact_mod_cast hR0.trans hR
    exact add_nonneg (div_nonneg hjq (by linarith)) (pow_nonneg hrq _)

/-- ONE CHECK, OTHER SECTOR. -/
theorem other_dom (np : Params) {qg rho : ℚ} (hA : Dom piA muA a) (hB : Dom piB muB b)
    (ha : TriOK a) (hb : TriOK b) (hmB : ∀ A A', 0 ≤ muB A A') (_hpA : 0 ≤ piA)
    (_hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muA A A') (hqg : 0 ≤ qg) {rhoR : ℝ} (hR0 : 0 ≤ rhoR)
    (hR : rhoR ≤ rho) (hrho : rho < 1) :
    Dom ((piA + piB) / (1 - rhoR) + rhoR ^ np.K)
      (fun A A' => otherMu muA muB qg A A' / (1 - rhoR)) (otherS np qg rho a b) ∧
    TriOK (otherS np qg rho a b) := by
  rw [otherS_eq]
  have hrho' : (rho : ℝ) < 1 := by exact_mod_cast hrho
  have hd1 : 0 < 1 - (rho : ℝ) := by linarith
  have hd2 : 1 - (rho : ℝ) ≤ 1 - rhoR := by linarith
  have hc0 : (0 : ℚ) ≤ 1 / (1 - rho) := by apply div_nonneg zero_le_one; linarith
  have okP : ok (pmodes addM (wholeL a) (wholeL b)) :=
    ok_addM (ok_shift ha.2.1 ha.2.2.1) (ok_shift hb.2.1 hb.2.2.1)
  have okS : ok (scaleW (pmodes addM (wholeL a) (wholeL b)) (1 / (1 - rho))) := ok_scaleW okP hc0
  have hout := normT_ok okS hqg
  have twout := normT_tw okS qg
  have hpa : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
  have hpb : (0 : ℝ) ≤ b.1 := by exact_mod_cast hb.1
  refine ⟨⟨?_, fun A A' hAA => ?_⟩, ?_⟩
  · show _ ≤ (((a.1 + b.1) / (1 - rho) + rho ^ np.K : ℚ) : ℝ)
    push_cast
    exact add_le_add (div_le_div₀ (by linarith) (by linarith [hA.1, hB.1]) hd1 hd2)
      (pow_le_pow_left₀ hR0 hR _)
  · show prime2 _ A A' ≤ mom (normT (scaleW (pmodes addM (wholeL a) (wholeL b))
      (1 / (1 - rho))) qg).1 A.card * ((normT (scaleW (pmodes addM (wholeL a) (wholeL b))
      (1 / (1 - rho))) qg).2 : ℝ) ^ A'.card
    by_cases h0 : A = ∅ ∧ A' = ∅
    · obtain ⟨rfl, rfl⟩ := h0
      unfold prime2
      rw [if_pos ⟨rfl, rfl⟩, Finset.card_empty, pow_zero, mul_one, mom_zero, twout]
      simp
    · unfold prime2
      rw [if_neg h0]
      dsimp only
      unfold otherMu
      have hg : (0 : ℝ) ≤ (qg : ℝ) ^ A'.card := pow_nonneg (by exact_mod_cast hqg) _
      have hS : ∑ A2 ∈ A.powerset, wholeMu muA A2 * prime (wholeMu muB) (A \ A2) ≤
          mom (pmodes addM (wholeL a) (wholeL b)) A.card := by
        rw [← sum_union]
        refine Finset.sum_le_sum fun A2 _ => mul_le_mul (whole_le hA A2) ?_
          (prime_nonneg (wholeMu_nonneg hmB) _) (mom_nonneg (ok_shift ha.2.1 ha.2.2.1) _)
        unfold prime
        split_ifs with h0'
        · rw [h0', Finset.card_empty]; exact one_le_mom0 hb _
        · exact whole_le hB _
      have hS0 : 0 ≤ ∑ A2 ∈ A.powerset, wholeMu muA A2 * prime (wholeMu muB) (A \ A2) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (wholeMu_nonneg hmA _)
          (prime_nonneg (wholeMu_nonneg hmB) _)
      calc (∑ A2 ∈ A.powerset, wholeMu muA A2 * prime (wholeMu muB) (A \ A2)) *
            (qg : ℝ) ^ A'.card / (1 - rhoR)
          ≤ mom (pmodes addM (wholeL a) (wholeL b)) A.card * (qg : ℝ) ^ A'.card /
              (1 - (rho : ℝ)) :=
            div_le_div₀ (mul_nonneg (mom_nonneg okP _) hg) (mul_le_mul_of_nonneg_right hS hg)
              hd1 hd2
        _ = mom (scaleW (pmodes addM (wholeL a) (wholeL b)) (1 / (1 - rho))) A.card *
            (qg : ℝ) ^ A'.card := by
            rw [mom_scaleW]; push_cast; ring
        _ ≤ _ := by
            apply normT_dom okS hqg
            by_contra hc
            apply h0
            exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  · refine ⟨?_, hout.1, hout.2, le_of_eq twout.symm⟩
    show (0 : ℚ) ≤ (a.1 + b.1) / (1 - rho) + rho ^ np.K
    have hrq : (0 : ℚ) ≤ rho := by exact_mod_cast hR0.trans hR
    exact add_nonneg (div_nonneg (add_nonneg ha.1 hb.1) (by linarith)) (pow_nonneg hrq _)

end Check

/-! ### Through the tree -/

/-- rational per-node parameters -/
structure QParams where
  K : ℕ
  wmin : ℕ
  qm : ℚ
  qg : Bool → ℚ
  rhoStep : ℚ

def QParams.toR (np : QParams) : Params :=
  ⟨np.K, np.wmin, (np.qm : ℝ), fun s => (np.qg s : ℝ), (np.rhoStep : ℝ)⟩

/-- a tree whose leaves carry triples -/
inductive QTree (C : Type*) where
  | leaf (T : Bool → Tri) : QTree C
  | node (x : Bool) (np : QParams) (l r : QTree C) : QTree C

variable [Fintype C]

/-- the two-sector node in closed form -/
def nodeQ (np : QParams) (x : Bool) (a b : Bool → Tri) : Bool → Tri := fun s =>
  if s = x then checkX (Fintype.card C) np.toR np.qm (np.qg x) np.rhoStep (a x) (b x)
  else otherS np.toR (np.qg s) (rhoQ (Fintype.card C) np.rhoStep (a x) (b x)) (a s) (b s)

/-- THE PROGRAM: the triples of the root block, computed by iterating `nodeQ` -/
def triQ : QTree C → Bool → Tri
  | .leaf T => T
  | .node x np l r => nodeQ (C := C) np x (triQ l) (triQ r)

/-- the tree of the tree theorem with leaf numbers read from the leaf triples -/
noncomputable def QTree.toT : QTree C → TTree C
  | .leaf T => .leaf (fun s => ((T s).1 : ℝ))
      (fun s A A' => mom (T s).2.1 A.card * ((T s).2.2 : ℝ) ^ A'.card)
  | .node x np l r => .node x np.toR (QTree.toT l) (QTree.toT r)

/-- admissibility in closed form: valid leaf triples, nonnegative step parameters, `ρ_Q < 1` -/
def AdmQ : QTree C → Prop
  | .leaf T => ∀ s, TriOK (T s)
  | .node x np l r => AdmQ l ∧ AdmQ r ∧ 0 ≤ np.qm ∧ (∀ s, 0 ≤ np.qg s) ∧ 0 ≤ np.rhoStep ∧
      rhoQ (Fintype.card C) np.rhoStep (triQ (C := C) l x) (triQ (C := C) r x) < 1

/-- The numbers of the two-sector shared tree theorem are dominated by the closed-form
triples, at every node; in particular `AdmT` holds. -/
theorem triQ_dom : ∀ t : QTree C, AdmQ t → AdmT (QTree.toT t) ∧
    ∀ s, Dom ((numsT (QTree.toT t)).1 s) ((numsT (QTree.toT t)).2 s) (triQ t s) ∧
      TriOK (triQ t s) := by
  intro t
  induction t with
  | leaf T =>
    intro h
    refine ⟨⟨fun s => by show (0 : ℝ) ≤ ((T s).1 : ℝ); exact_mod_cast (h s).1, fun s A A' => mul_nonneg
      (mom_nonneg (h s).2.1 _) (pow_nonneg (by exact_mod_cast (h s).2.2.1) _)⟩,
      fun s => ⟨⟨le_rfl, fun A A' _ => ?_⟩, h s⟩⟩
    show prime2 (fun A A' => mom (T s).2.1 A.card * ((T s).2.2 : ℝ) ^ A'.card) A A' ≤ _
    unfold prime2
    split_ifs with h0
    · rw [h0.1, h0.2, Finset.card_empty, pow_zero, mul_one, mom_zero]
      exact_mod_cast (h s).2.2.2
    · exact le_rfl
  | node x np l r ihl ihr =>
    rintro ⟨hl, hr, hqm, hqg, hrs, hrho⟩
    obtain ⟨al, dl⟩ := ihl hl
    obtain ⟨ar, dr⟩ := ihr hr
    obtain ⟨pl, ml⟩ := numsT_nonneg _ al
    obtain ⟨pr, mr⟩ := numsT_nonneg _ ar
    have key := check_dom (C := C) np.toR (qm := np.qm) (qg := np.qg x) (rs := np.rhoStep)
      (dl x).1 (dr x).1 (dl x).2 (dr x).2 (pl x) (pr x) (ml x) (mr x) hqm (hqg x) hrs hrho
    have hR : rhoT np.toR x (numsT (QTree.toT l)) (numsT (QTree.toT r)) ≤
        (rhoQ (Fintype.card C) np.rhoStep (triQ l x) (triQ r x) : ℝ) := key.1
    have hrho' : (rhoQ (Fintype.card C) np.rhoStep (triQ l x) (triQ r x) : ℝ) < 1 := by
      exact_mod_cast hrho
    refine ⟨⟨al, ar, by show (0 : ℝ) ≤ (np.qm : ℝ); exact_mod_cast hqm,
      fun s => by show (0 : ℝ) ≤ (np.qg s : ℝ); exact_mod_cast hqg s,
      by show (0 : ℝ) ≤ (np.rhoStep : ℝ); exact_mod_cast hrs, lt_of_le_of_lt hR hrho'⟩,
      fun s => ?_⟩
    by_cases hs : s = x
    · subst hs
      have e1 : (numsT (QTree.toT (.node s np l r))).1 s =
          junkS ((numsT (QTree.toT l)).1 s) ((numsT (QTree.toT r)).1 s)
            ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) np.qm np.wmin /
            (1 - rhoS ((numsT (QTree.toT l)).1 s) ((numsT (QTree.toT r)).1 s)
              ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) np.rhoStep) +
          rhoS ((numsT (QTree.toT l)).1 s) ((numsT (QTree.toT r)).1 s)
              ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) np.rhoStep ^ np.K := by
        simp only [QTree.toT, numsT, nodeNumsT, rhoT, QParams.toR, if_true]
      have e2 : (numsT (QTree.toT (.node s np l r))).2 s = fun A A' =>
          jointS ((numsT (QTree.toT l)).1 s) ((numsT (QTree.toT r)).1 s)
            ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) np.qm (np.qg s) A A' /
            (1 - rhoS ((numsT (QTree.toT l)).1 s) ((numsT (QTree.toT r)).1 s)
              ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) np.rhoStep) := by
        simp only [QTree.toT, numsT, nodeNumsT, rhoT, QParams.toR, if_true]
      have e3 : triQ (.node s np l r) s =
          checkX (Fintype.card C) np.toR np.qm (np.qg s) np.rhoStep (triQ l s) (triQ r s) := by
        simp only [triQ, nodeQ, if_true]
      rw [e1, e2, e3]
      exact key.2
    · have e1 : (numsT (QTree.toT (.node x np l r))).1 s =
          ((numsT (QTree.toT l)).1 s + (numsT (QTree.toT r)).1 s) /
            (1 - rhoT np.toR x (numsT (QTree.toT l)) (numsT (QTree.toT r))) +
          rhoT np.toR x (numsT (QTree.toT l)) (numsT (QTree.toT r)) ^ np.toR.K := by
        simp only [QTree.toT, numsT, nodeNumsT, hs, if_false]
      have e2 : (numsT (QTree.toT (.node x np l r))).2 s = fun A A' =>
          otherMu ((numsT (QTree.toT l)).2 s) ((numsT (QTree.toT r)).2 s) (np.qg s) A A' /
            (1 - rhoT np.toR x (numsT (QTree.toT l)) (numsT (QTree.toT r))) := by
        simp only [QTree.toT, numsT, nodeNumsT, hs, if_false, QParams.toR]
      have e3 : triQ (.node x np l r) s = otherS np.toR (np.qg s)
          (rhoQ (Fintype.card C) np.rhoStep (triQ l x) (triQ r x)) (triQ l s) (triQ r s) := by
        simp only [triQ, nodeQ, hs, if_false]
      rw [e1, e2, e3]
      have hR0 : 0 ≤ rhoT np.toR x (numsT (QTree.toT l)) (numsT (QTree.toT r)) :=
        rhoS_nonneg (pl x) (pr x) (ml x) (mr x)
          (by show (0 : ℝ) ≤ (np.rhoStep : ℝ); exact_mod_cast hrs)
      exact other_dom np.toR (dl s).1 (dr s).1 (dl s).2 (dr s).2 (mr s) (pl s) (pr s) (ml s)
        (hqg s) hR0 hR hrho

/-- Probability form at the root: with the tree hypotheses, junk and whole-dirt moments of the
root block are bounded by the closed-form triple computed by `triQ`. -/
theorem triQ_root_pr {S : Type*} [DecidableEq S] [Fintype S] {P : Finset S → ℝ}
    (hP : ∀ F, 0 ≤ P F) {w : S → ℝ} (hLS : LS P w) (hw : ∀ s, 0 ≤ w s) (ph : TPhys S C)
    (t : QTree C) (p : TPos) (hadm : AdmQ t) (hg : GoodT ph w (QTree.toT t) p)
    (hd : DisjT ph (QTree.toT t) p) (s : Bool) :
    Pr P ((blkT ph (QTree.toT t) p).1 s) ≤ ((triQ t s).1 : ℝ) ∧
    ∀ A : Finset C, A.Nonempty →
      Pr P (momEv ((blkT ph (QTree.toT t) p).1 s)
        (fun c => (blkT ph (QTree.toT t) p).2.1 s c ∪ (blkT ph (QTree.toT t) p).2.2 s c) A)
        ≤ mom (shift (triQ t s).2.1 (triQ t s).2.2) A.card := by
  obtain ⟨hadmT, hdom⟩ := triQ_dom t hadm
  have h := tree_two_pr hP hLS hw ph (QTree.toT t) p hadmT hg hd s
  exact ⟨h.1.trans (hdom s).1.1, fun A hA => (h.2 A hA).trans (whole_le (hdom s).1 A)⟩

end ModesT

#print axioms ModesT.normT_dom
#print axioms ModesT.check_dom
#print axioms ModesT.other_dom
#print axioms ModesT.triQ_dom
#print axioms ModesT.triQ_root_pr

end FTQC
