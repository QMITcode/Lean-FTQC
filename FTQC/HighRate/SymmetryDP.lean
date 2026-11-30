/-
# Kernel-checked `SynBST`, coset-collapsed $t=1$ backward DP, Born symmetry, and non-vacuity

* `SynBST`: balanced binary search tree decoder (`ℕ → ℕ`) with $O(\log |\text{LUT}|)$ kernel lookup.
* `chkFHLUT_false_of_collision`: two single-location collision witness universally refutes
  `(chkFHLUT ... dec ops).1 = true` for every `dec : ℕ → ℕ` (used for Plant P2).
* `chkFHLUTMask`, `LocCosetSpec`, `checkLocCoset`, `ft_of_checksH_t1_cosets`: $t=1$ fault tolerance
  theorem allowing specified stabilizer-coset preparation/encoding locations where a coset of
  local Paulis acts identically on the prefix state up to orthogonal-syndrome coset representatives.
* `born_half_of_sym`: certifies exact `(1/2, 1/2)` Born distribution on a random-output bit
  while preserving deterministic zero slots.
* `pauliAdvH`, `tvDist_pos_of_bad_pair`: unified non-vacuity theorem under `Q.bern p` (`0 < p < 1`)
  for both deterministic and random-output circuits.
-/
import Mathlib
import FTQC.HighRate.DistanceCert
import FTQC.Quantum.NonVac

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Binary search tree syndrome decoder (`SynBST`) -/

/-- Balanced binary search tree mapping nonzero syndromes `k` to output correction masks `v`. -/
inductive SynBST where
  | leaf : SynBST
  | node : ℕ → ℕ → SynBST → SynBST → SynBST
  deriving Repr, DecidableEq

/-- Lookup in `SynBST`; misses (including `0` when omitted) return `0`. -/
def SynBST.lookup : SynBST → ℕ → ℕ
  | .leaf, _ => 0
  | .node k v l r, q =>
      if Nat.blt q k then l.lookup q else if Nat.blt k q then r.lookup q else v

/-! ## Bitmask and single-tick wrapper helpers -/

/-- Wraps a flat list of operations as a single-tick `CircuitH n`. -/
def opsCircuit {n : ℕ} (ops : List (OpH n)) : CircuitH n := ⟨[ops]⟩

@[simp] lemma opsCircuit_locs {n : ℕ} (ops : List (OpH n)) : (opsCircuit ops).locs = ops := by
  simp [opsCircuit, CircuitH.locs, CircuitH.idles, CircuitH.preppedBefore]

private lemma list_get_of_eq {α : Type*} {l1 l2 : List α} (heq : l1 = l2) (i : ℕ)
    (h1 : i < l1.length) (h2 : i < l2.length) :
    l1.get ⟨i, h1⟩ = l2.get ⟨i, h2⟩ := by
  subst heq; rfl

@[simp] lemma opsCircuit_get {n : ℕ} (ops : List (OpH n)) (i : ℕ)
    (h1 : i < (opsCircuit ops).locs.length) (h2 : i < ops.length) :
    (opsCircuit ops).locs.get ⟨i, h1⟩ = ops.get ⟨i, h2⟩ :=
  list_get_of_eq (opsCircuit_locs ops) i h1 h2

lemma toPat_two_pow {n : ℕ} (q : Fin n) : toPat n (2 ^ q.val) = single q := by
  funext i
  simp only [toPat, single]
  by_cases h : i = q
  · subst h
    simp [Nat.testBit_two_pow_self]
  · have hne : q.val ≠ i.val := fun hval => h (Fin.ext hval.symm)
    simp [Pi.single_eq_of_ne h, hne]

lemma propPatH_eq_toPPH {n : ℕ} (ops : List (OpH n)) (a b : ℕ) :
    propPatH ops (toPat n a, toPat n b) = toPPH (iterNH ops (a, b, 0)) := by
  have h := frameH_zero_eq (opsCircuit ops) a b ops.length (by simp)
  simp only [opsCircuit_locs, List.take_length] at h
  have hfr : frameH (opsCircuit ops) (fun _ => 0) (toPat n a, toPat n b) ops.length =
      propPatH ops (toPat n a, toPat n b) := by
    change frameH (opsCircuit ops) 0 (toPat n a, toPat n b) ops.length = _
    clear h
    have aux : ∀ l : List (OpH n), ∀ v : Pat n × Pat n,
        frameH (opsCircuit l) 0 v l.length = propPatH l v := by
      intro l
      induction l with
      | nil => intro v; rfl
      | cons op rest ih =>
        intro v
        have hlen : (op :: rest).length = rest.length + 1 := rfl
        suffices ∀ k ≤ rest.length, ∀ w,
            frameH (opsCircuit (op :: rest)) 0 w (k + 1) =
              frameH (opsCircuit rest) 0 (op.fwd w) k by
          rw [hlen, this rest.length le_rfl v, ih, propPatH_cons]
        intro k hk w
        induction k generalizing w with
        | zero => simp [frameH, opsCircuit_locs]
        | succ k ihk =>
          have h0 : k < (opsCircuit (op :: rest)).locs.length := by simp; omega
          have h1 : k + 1 < (opsCircuit (op :: rest)).locs.length := by simp; omega
          have h2 : k < (opsCircuit rest).locs.length := by simp; omega
          have h3 : k < rest.length := by omega
          conv_lhs => rw [frameH]; simp only [h1, dif_pos, Pi.zero_apply, zero_add]
          conv_rhs => rw [frameH]; simp only [h2, dif_pos, Pi.zero_apply, zero_add]
          rw [ihk (by omega) w, opsCircuit_get (op :: rest) (k + 1) h1 (by simp; omega),
            opsCircuit_get rest k h2 h3]
          rfl
    exact aux ops (toPat n a, toPat n b)
  rw [← hfr, h.1]

/-- Bitmask `m` is supported on qubit list `qs`. -/
def maskInQubits (n : ℕ) (qs : List (Fin n)) (m : ℕ) : Bool :=
  (List.finRange n).all fun i => !m.testBit i.val || qs.elem i

lemma maskInQubits_sound (n : ℕ) (qs : List (Fin n)) (m : ℕ)
    (h : maskInQubits n qs m = true) : ∀ i : Fin n, i ∉ qs → toPat n m i = 0 := by
  intro i hi
  unfold maskInQubits at h
  rw [List.all_eq_true] at h
  have hi' := h i (List.mem_finRange i)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_true_eq] at hi'
  rcases hi' with hbit | hmem
  · simp [toPat, hbit]
  · exact absurd hmem hi

lemma toPat_testBit_detBits {m : ℕ} (rows : List ℕ) (r : Pat m)
    (idx : ℕ) (hi : idx < rows.length) :
    (toPat rows.length (detBits rows r)) ⟨idx, hi⟩ =
      if dot (toPat m rows[idx]) r = 1 then 1 else 0 := by
  induction rows generalizing idx with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [detBits, List.foldr_cons]
    cases idx with
    | zero =>
      simp only [toPat_apply, List.getElem_cons_zero, Nat.testBit_bit_zero]
      cases h : decide (dot (toPat m w) r = 1) <;> simp_all
    | succ idx' =>
      have hi' : idx' < ws.length := by simp at hi; omega
      have hsub := ih idx' hi'
      simp only [toPat_apply, Nat.testBit_bit_succ, List.getElem_cons_succ] at hsub ⊢
      exact hsub

/-! ## Universal `chkFHLUT` refutation from a collision witness -/

section Refute

/-- Checks whether `(k1, a1, b1)` and `(k2, a2, b2)` collide under `synRows` vs `outRows`. -/
def checkCollisionWitness (n : ℕ) (synRows outRows : List ℕ) (ops : List (OpH n))
    (k1 a1 b1 k2 a2 b2 : ℕ) : Bool :=
  if hk1 : k1 < ops.length then
    if hk2 : k2 < ops.length then
      maskInQubits n (ops[k1]).qubits a1 &&
      maskInQubits n (ops[k1]).qubits b1 &&
      maskInQubits n (ops[k2]).qubits a2 &&
      maskInQubits n (ops[k2]).qubits b2 &&
      (let f1 := (iterNH (ops.drop (k1 + 1)) (a1, b1, 0)).1
       let f2 := (iterNH (ops.drop (k2 + 1)) (a2, b2, 0)).1
       detBitsN n synRows f1 == detBitsN n synRows f2 &&
       detBitsN n outRows f1 != detBitsN n outRows f2)
    else false
  else false

theorem chkFHLUT_false_of_collision {n : ℕ} (synRows outRows : List ℕ) (ops : List (OpH n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t)
    (k1 a1 b1 k2 a2 b2 : ℕ)
    (hw : checkCollisionWitness n synRows outRows ops k1 a1 b1 k2 a2 b2 = true) :
    ∀ dec : ℕ → ℕ, (chkFHLUT n synRows outRows dec ops).1 = false := by
  intro dec
  by_contra htrue
  have hdp : (chkFHLUT n synRows outRows dec ops).1 = true := by
    cases hb : (chkFHLUT n synRows outRows dec ops).1 <;> simp_all
  unfold checkCollisionWitness at hw
  split_ifs at hw with hk1 hk2
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hw
  rcases hw with ⟨⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩, hsyn, hout⟩
  have h1 := chkFHLUT_sound synRows outRows dec ops hops hdp k1 hk1 (toPat n a1) (toPat n b1)
    (maskInQubits_sound n _ a1 ha1) (maskInQubits_sound n _ b1 hb1)
  have h2 := chkFHLUT_sound synRows outRows dec ops hops hdp k2 hk2 (toPat n a2) (toPat n b2)
    (maskInQubits_sound n _ a2 ha2) (maskInQubits_sound n _ b2 hb2)
  rw [propPatH_eq_toPPH] at h1
  rw [propPatH_eq_toPPH] at h2
  simp only [toPPH] at h1 h2
  rw [detBits_toPat, detBits_toPat] at h1 h2
  change dec (detBitsN n synRows (iterNH (ops.drop (k1 + 1)) (a1, b1, 0)).1) =
      detBitsN n outRows (iterNH (ops.drop (k1 + 1)) (a1, b1, 0)).1 at h1
  change dec (detBitsN n synRows (iterNH (ops.drop (k2 + 1)) (a2, b2, 0)).1) =
      detBitsN n outRows (iterNH (ops.drop (k2 + 1)) (a2, b2, 0)).1 at h2
  rw [hsyn, h2] at h1
  exact hout h1.symm

end Refute

/-! ## Generic `tvDist` bound from single-fault equivalence -/

lemma tvDist_le_pr_of_eq_good {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    {E O : Type*} [Fintype E] [Fintype O] [DecidableEq O]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0)
    (D : Pat n → O) (Bad : Finset (Finset (LocH C)))
    (heq : ∀ F, F ∉ Bad → ∀ o, condOutDist C adv F (env0 F) D o = idealDistH C D o) :
    tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤ CoverAlgebra.Pr P Bad := by
  rw [tvDist_eq_sum_pos _ _
    (outDistH_sum_one C hC P hPlaw.sum_one adv hadv env0 henv D)
    (idealDistH_sum_one C hC D)]
  have hpt : ∀ o, max 0 (idealDistH C D o - outDistH C P adv env0 D o) ≤
      ∑ F ∈ Bad, P F * idealDistH C D o := by
    intro o
    have hid : idealDistH C D o = ∑ F, P F * idealDistH C D o := by
      rw [← Finset.sum_mul, hPlaw.sum_one, one_mul]
    have hdiff : idealDistH C D o - outDistH C P adv env0 D o =
        ∑ F ∈ Bad, P F * (idealDistH C D o - condOutDist C adv F (env0 F) D o) := by
      conv_lhs => rw [hid, outDistH, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Bad)]
      have hgood0 : ∑ F ∈ Finset.univ.filter (fun F => ¬ F ∈ Bad),
          (P F * idealDistH C D o - P F * condOutDist C adv F (env0 F) D o) = 0 := by
        apply Finset.sum_eq_zero
        intro F hF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
        rw [heq F hF o, sub_self]
      rw [hgood0, add_zero]
      have hBadEq : Finset.univ.filter (· ∈ Bad) = Bad := by ext x; simp
      rw [hBadEq]
      refine Finset.sum_congr rfl fun F _ => ?_
      ring
    have hle : idealDistH C D o - outDistH C P adv env0 D o ≤
        ∑ F ∈ Bad, P F * idealDistH C D o := by
      rw [hdiff]
      refine Finset.sum_le_sum fun F _ => ?_
      have hP0 := hPlaw.nonneg F
      have hc0 := condOutDist_nonneg C adv F (env0 F) D o
      nlinarith
    have hnonneg : 0 ≤ ∑ F ∈ Bad, P F * idealDistH C D o :=
      Finset.sum_nonneg fun F _ => mul_nonneg (hPlaw.nonneg F) (idealDistH_nonneg C D o)
    exact max_le hnonneg hle
  calc
    ∑ o, max 0 (idealDistH C D o - outDistH C P adv env0 D o)
        ≤ ∑ o, ∑ F ∈ Bad, P F * idealDistH C D o := Finset.sum_le_sum fun o _ => hpt o
    _ = ∑ F ∈ Bad, P F * ∑ o, idealDistH C D o := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun F _ => (Finset.mul_sum _ _ _).symm
    _ = CoverAlgebra.Pr P Bad := by
          rw [idealDistH_sum_one C hC D]
          simp [CoverAlgebra.Pr]

lemma pr_pairBad_le {n : ℕ} (C : CircuitH n) {p : ℝ}
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hLS : CoverAlgebra.LS P (fun _ => p)) :
    CoverAlgebra.Pr P (Finset.univ.filter fun F : Finset (LocH C) => 2 ≤ F.card) ≤
      (C.locs.length.choose 2 : ℝ) * p ^ 2 := by
  set Bad : Finset (Finset (LocH C)) := Finset.univ.filter fun F => 2 ≤ F.card
  have hcov : CoverAlgebra.Covered Bad (Finset.univ.powersetCard 2) := by
    intro F hF
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hF
    exact ⟨G, by simp [Finset.mem_powersetCard, hGc], hG⟩
  refine (CoverAlgebra.L1_cover_bound hPlaw.nonneg hLS hcov).trans (le_of_eq ?_)
  unfold CoverAlgebra.weight CoverAlgebra.wpow
  rw [Finset.sum_congr rfl (fun G hG => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hG).2])]
  simp [Finset.card_powersetCard]

/-! ## Masked `chkFHLUT` and Stabilizer-Coset Certificate (`ft_of_checksH_t1_cosets`) -/

section CosetDP

/-- Helper for `chkFHLUTMask` threading the current location index `idx` forward. -/
def chkFHLUTMaskAux (n : ℕ) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) : List (OpH n) → Bool × DSt × DSt
  | [] => (true, dpInit n synRows, dpInit n outRows)
  | op :: rest =>
      let r := chkFHLUTMaskAux n skipIdxs (idx + 1) synRows outRows dec rest
      let okLoc := skipIdxs.elem idx || (effPairList r.2.1 r.2.2 op.qubits).all (fun p => dec p.1 == p.2)
      (r.1 && okLoc, dpStepH op r.2.1, dpStepH op r.2.2)

/-- Backward DP checking `dec eSyn == eOut` on every location index NOT in `skipIdxs`. -/
def chkFHLUTMask (n : ℕ) (skipIdxs : List ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n)) : Bool × DSt × DSt :=
  chkFHLUTMaskAux n skipIdxs 0 synRows outRows dec ops

lemma chkFHLUTMaskAux_invH (n : ℕ) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t) :
    InvH synRows ops (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec ops).2.1 ∧
      InvH outRows ops (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec ops).2.2 := by
  induction ops generalizing idx with
  | nil => exact ⟨invH_init synRows, invH_init outRows⟩
  | cons op rest ih =>
    have hop : ∀ c t, op = .cx c t → c ≠ t := hops op (by simp)
    obtain ⟨ihS, ihO⟩ := ih (idx + 1) (fun o ho => hops o (by simp [ho]))
    exact ⟨invH_step synRows op hop rest _ ihS, invH_step outRows op hop rest _ ihO⟩

lemma chkFHLUTMask_sound_aux (n : ℕ) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (suffix : List (OpH n))
    (hsuff : ∀ op ∈ suffix, ∀ c t, op = .cx c t → c ≠ t)
    (h : (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec suffix).1 = true)
    (j : ℕ) (hj : j < suffix.length) (hnot : idx + j ∉ skipIdxs)
    (a b : Pat n)
    (ha : ∀ q, q ∉ (suffix.get ⟨j, hj⟩).qubits → a q = 0)
    (hb : ∀ q, q ∉ (suffix.get ⟨j, hj⟩).qubits → b q = 0) :
    dec (detBits synRows (propPatH (suffix.drop (j + 1)) (a, b)).1) =
      detBits outRows (propPatH (suffix.drop (j + 1)) (a, b)).1 := by
  induction suffix generalizing idx j with
  | nil => simp at hj
  | cons op rest ih =>
    have hrest : ∀ o ∈ rest, ∀ c t, o = .cx c t → c ≠ t :=
      fun o ho => hsuff o (by simp [ho])
    unfold chkFHLUTMaskAux at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hr, hloc⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hnot
      rcases hloc with hskip | hall
      · exact absurd hskip hnot
      · obtain ⟨hIS, hIO⟩ := chkFHLUTMaskAux_invH n skipIdxs (idx + 1) synRows outRows dec rest hrest
        have hmem := effPairList_complete synRows outRows rest _ _ hIS hIO op.qubits a b ha hb
        exact hall _ hmem
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hnot' : (idx + 1) + j' ∉ skipIdxs := by
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hnot
      exact ih (idx + 1) hrest hr j' hj' hnot' ha hb

lemma chkFHLUTMask_sound (n : ℕ) (skipIdxs : List ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (ops : List (OpH n)) (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t)
    (h : (chkFHLUTMask n skipIdxs synRows outRows dec ops).1 = true)
    (k : ℕ) (hk : k < ops.length) (hnot : k ∉ skipIdxs) (a b : Pat n)
    (ha : ∀ j, j ∉ (ops.get ⟨k, hk⟩).qubits → a j = 0)
    (hb : ∀ j, j ∉ (ops.get ⟨k, hk⟩).qubits → b j = 0) :
    dec (detBits synRows (propPatH (ops.drop (k + 1)) (a, b)).1) =
      detBits outRows (propPatH (ops.drop (k + 1)) (a, b)).1 := by
  have hnot' : 0 + k ∉ skipIdxs := by simpa using hnot
  exact chkFHLUTMask_sound_aux n skipIdxs 0 synRows outRows dec ops hops h k hk hnot' a b ha hb

/-- Enumerates all Pauli bitmask pairs `(a, b)` supported on `qs`. -/
def paulisOnQubits (n : ℕ) : List (Fin n) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | q :: qs => (paulisOnQubits n qs).flatMap fun (a, b) =>
      [(a, b), (a ^^^ 2 ^ q.val, b), (a, b ^^^ 2 ^ q.val), (a ^^^ 2 ^ q.val, b ^^^ 2 ^ q.val)]

lemma paulisOnQubits_complete (n : ℕ) (qs : List (Fin n)) (a b : Pat n)
    (ha : a ∈ supported qs.toFinset) (hb : b ∈ supported qs.toFinset) :
    ∃ p ∈ paulisOnQubits n qs, toPat n p.1 = a ∧ toPat n p.2 = b := by
  induction qs generalizing a b with
  | nil =>
    have ha0 : a = 0 := funext fun i => by
      simp only [supported, List.toFinset_nil, mem_filter, mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true, forall_true_left] at ha
      exact ha i
    have hb0 : b = 0 := funext fun i => by
      simp only [supported, List.toFinset_nil, mem_filter, mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true, forall_true_left] at hb
      exact hb i
    refine ⟨(0, 0), by simp [paulisOnQubits], ?_, ?_⟩
    · funext i; rw [ha0]; simp [toPat]
    · funext i; rw [hb0]; simp [toPat]
  | cons q qs ih =>
    let a' : Pat n := Function.update a q 0
    let b' : Pat n := Function.update b q 0
    have ha' : a' ∈ supported qs.toFinset := by
      simp only [supported, mem_filter, mem_univ, true_and] at ha ⊢
      intro i hi
      by_cases hq : i = q
      · subst hq; simp [a']
      · simp only [a', Function.update_of_ne hq]
        apply ha i
        simp [hi, hq]
    have hb' : b' ∈ supported qs.toFinset := by
      simp only [supported, mem_filter, mem_univ, true_and] at hb ⊢
      intro i hi
      by_cases hq : i = q
      · subst hq; simp [b']
      · simp only [b', Function.update_of_ne hq]
        apply hb i
        simp [hi, hq]
    obtain ⟨⟨pa, pb⟩, hmem, hpa, hpb⟩ := ih a' b' ha' hb'
    have hdecompA : ∀ x : Pat n, x = Function.update x q 0 + x q • single q := by
      intro x; funext i
      by_cases hq : i = q
      · subst hq; simp [single]
      · simp [single, Pi.single_eq_of_ne hq, Function.update_of_ne hq]
    have hdecompB := hdecompA b
    have hdecompA' := hdecompA a
    rcases z2_cases (a q) with haq | haq <;> rcases z2_cases (b q) with hbq | hbq
    · refine ⟨(pa, pb), ?_, ?_, ?_⟩
      · simp only [paulisOnQubits, List.mem_flatMap]
        exact ⟨(pa, pb), hmem, by simp⟩
      · rw [hpa, hdecompA', haq, zero_smul, add_zero]
      · rw [hpb, hdecompB, hbq, zero_smul, add_zero]
    · refine ⟨(pa, pb ^^^ 2 ^ q.val), ?_, ?_, ?_⟩
      · simp only [paulisOnQubits, List.mem_flatMap]
        exact ⟨(pa, pb), hmem, by simp⟩
      · rw [hpa, hdecompA', haq, zero_smul, add_zero]
      · rw [toPat_xor, toPat_two_pow, hpb]; rw [hdecompB, hbq, one_smul]
    · refine ⟨(pa ^^^ 2 ^ q.val, pb), ?_, ?_, ?_⟩
      · simp only [paulisOnQubits, List.mem_flatMap]
        exact ⟨(pa, pb), hmem, by simp⟩
      · rw [toPat_xor, toPat_two_pow, hpa]; rw [hdecompA', haq, one_smul]
      · rw [hpb, hdecompB, hbq, zero_smul, add_zero]
    · refine ⟨(pa ^^^ 2 ^ q.val, pb ^^^ 2 ^ q.val), ?_, ?_, ?_⟩
      · simp only [paulisOnQubits, List.mem_flatMap]
        exact ⟨(pa, pb), hmem, by simp⟩
      · rw [toPat_xor, toPat_two_pow, hpa]; rw [hdecompA', haq, one_smul]
      · rw [toPat_xor, toPat_two_pow, hpb]; rw [hdecompB, hbq, one_smul]

/-- Checks that `m` has no set bits on `.prepT q` qubits inside `ops`. -/
def noPrepT {n : ℕ} (ops : List (OpH n)) (m : ℕ) : Bool :=
  ops.all fun op => match op with | .prepT q => !(m.testBit q.val) | _ => true

lemma noPrepT_sound {n : ℕ} (ops : List (OpH n)) (m : ℕ) (h : noPrepT ops m = true) :
    ∀ k (hk : k < ops.length) q, ops.get ⟨k, hk⟩ = .prepT q → (toPat n m) q = 0 := by
  intro k hk q hprep
  unfold noPrepT at h
  rw [List.all_eq_true] at h
  have hm := h (ops.get ⟨k, hk⟩) (List.get_mem ops ⟨k, hk⟩)
  rw [hprep] at hm
  simp only [Bool.not_eq_true'] at hm
  simp [toPat, hm]

/-- Checks pairwise distinctness of a `List ℕ` purely by decidable equality. -/
def listAllDistinct : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listAllDistinct xs

lemma listAllDistinct_sound (l : List ℕ) (h : listAllDistinct l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listAllDistinct, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

/-- Explicit stabilizer-coset witness at a single preparation/encoding location `locIdx`. -/
structure LocCosetSpec where
  locIdx : ℕ
  reps : List (ℕ × ℕ)
  members : List (ℕ × ℕ × ℕ × ℕ)
  deriving Repr, DecidableEq

/-- Kernel-decidable check verifying all local Paulis at `spec.locIdx` reduce modulo
prefix stabilizers to distinct-syndrome coset representatives that preserve `linearDec`. -/
def checkLocCoset (n : ℕ) (ops : List (OpH n)) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (spec : LocCosetSpec) : Bool :=
  if h : spec.locIdx < ops.length then
    let pref := ops.take (spec.locIdx + 1)
    let suff := ops.drop (spec.locIdx + 1)
    let op := ops[spec.locIdx]
    let covOK := (paulisOnQubits n op.qubits).all fun (a, b) =>
      spec.members.any fun e => e.1 == a && e.2.1 == b
    let memOK := spec.members.all fun (a, b, repIdx, zCert) =>
      if hr : repIdx < spec.reps.length then
        let rep := spec.reps[repIdx]
        let res := iterNH pref (0, zCert, 0)
        noPrepT pref zCert && res.1 == (a ^^^ rep.1) && res.2.1 == (b ^^^ rep.2)
      else false
    let repOK := spec.reps.all fun (a', b') =>
      let res := iterNH suff (a', b', 0)
      noPrepT suff a' && noPrepT suff b' &&
        dec (detBitsN n synRows res.1) == detBitsN n outRows res.1
    let synList := spec.reps.map fun (a', b') =>
      detBitsN n synRows (iterNH suff (a', b', 0)).1
    covOK && memOK && repOK && listAllDistinct synList
  else false

/-! ### Prefix/suffix execution and normalization helpers -/

lemma irunH_take {n : ℕ} {E : Type*} (C : CircuitH n) (k : ℕ) (hk : k + 1 ≤ C.locs.length)
    (ψ0 : Vec n E) (m : ℕ) (hm : m ≤ k + 1) :
    irunH C ψ0 m = irunH (opsCircuit (C.locs.take (k + 1))) ψ0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [irunH_succ, irunH_succ]
    have hm1 : m < C.locs.length := by omega
    have hm2 : m < (opsCircuit (C.locs.take (k + 1))).locs.length := by
      simp only [opsCircuit_locs, List.length_take]; omega
    simp only [hm1, hm2, dif_pos]
    rw [ih (by omega)]
    congr 1
    rw [opsCircuit_get _ m hm2 (by simp; omega)]
    exact List.getElem_take.symm

lemma irunH_drop {n : ℕ} {E : Type*} (C : CircuitH n) (k : ℕ) (hk : k + 1 ≤ C.locs.length)
    (ψ0 : Vec n E) (j : ℕ) :
    irunH C ψ0 (k + 1 + j) =
      irunH (opsCircuit (C.locs.drop (k + 1))) (irunH C ψ0 (k + 1)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega]
    rw [irunH_succ, irunH_succ]
    by_cases hlt : k + 1 + j < C.locs.length
    · have hlt2 : j < (opsCircuit (C.locs.drop (k + 1))).locs.length := by
        simp only [opsCircuit_locs, List.length_drop]; omega
      simp only [hlt, hlt2, dif_pos]
      rw [ih]
      congr 1
      rw [opsCircuit_get _ j hlt2 (by simp only [List.length_drop]; omega)]
      simp [List.getElem_drop]
    · have hlt2 : ¬ j < (opsCircuit (C.locs.drop (k + 1))).locs.length := by
        simp only [opsCircuit_locs, List.length_drop]; omega
      simp only [hlt, hlt2, dif_neg, not_false_eq_true]
      exact ih

lemma irunH_add_vec {n : ℕ} {E : Type*} (C : CircuitH n) (ψ φ : Vec n E) (j : ℕ) :
    irunH C (ψ + φ) j = irunH C ψ j + irunH C φ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [irunH_succ, irunH_succ, irunH_succ]
    split_ifs
    · rw [ih, OpH.act_add]
    · exact ih

lemma irunH_sum_vec {n : ℕ} {E : Type*} (C : CircuitH n) {ι : Type*} (s : Finset ι)
    (f : ι → Vec n E) (j : ℕ) :
    irunH C (∑ i ∈ s, f i) j = ∑ i ∈ s, irunH C (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [irunH_succ]; split_ifs
      · rw [ih]
        conv_lhs => rw [show (0 : Vec n E) = (0 : ℂ) • (0 : Vec n E) from (zero_smul _ _).symm]
        rw [OpH.act_smul, zero_smul]
      · exact ih
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, irunH_add_vec, ih]

lemma irunH_lift {n : ℕ} {E : Type*} (C : CircuitH n) (s : Vec n Unit) (φ : E → ℂ) (j : ℕ) :
    irunH C (Q.lift s φ) j = Q.lift (irunH C s j) φ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [irunH_succ, irunH_succ]
    split_ifs
    · rw [ih, OpH.act_lift]
    · exact ih

lemma runKH_singleton_before {n : ℕ} {E : Type*} [Fintype E] (C : CircuitH n) (adv : AdversaryH C E)
    (ℓ : LocH C) (ψ0 : Vec n E) (m : ℕ) (hm : m ≤ ℓ.val) :
    runKH C adv ({ℓ} : Finset (LocH C)) ψ0 m = irunH C ψ0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [runKH, irunH_succ]
    have hlt : m < C.locs.length := by omega
    have hnot : (⟨m, hlt⟩ : LocH C) ∉ ({ℓ} : Finset (LocH C)) := by
      simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
    simp only [stepKH, hlt, dif_pos, hnot, if_false, ih (by omega)]

lemma runKH_singleton_after {n : ℕ} {E : Type*} [Fintype E] (C : CircuitH n) (adv : AdversaryH C E)
    (ℓ : LocH C) (ψ : Vec n E) (j : ℕ) :
    runKH C adv ({ℓ} : Finset (LocH C)) ψ (ℓ.val + 1 + j) =
      irunH (opsCircuit (C.locs.drop (ℓ.val + 1)))
        (runKH C adv ({ℓ} : Finset (LocH C)) ψ (ℓ.val + 1)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show ℓ.val + 1 + (j + 1) = (ℓ.val + 1 + j) + 1 by omega]
    rw [runKH, irunH_succ]
    by_cases hlt : ℓ.val + 1 + j < C.locs.length
    · have hlt2 : j < (opsCircuit (C.locs.drop (ℓ.val + 1))).locs.length := by
        simp only [opsCircuit_locs, List.length_drop]; omega
      have hnot : (⟨ℓ.val + 1 + j, hlt⟩ : LocH C) ∉ ({ℓ} : Finset (LocH C)) := by
        simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      simp only [stepKH, hlt, hlt2, dif_pos, hnot, if_false, ih]
      congr 1
      rw [opsCircuit_get _ j hlt2 (by simp only [List.length_drop]; omega)]
      simp [List.getElem_drop]
    · have hlt2 : ¬ j < (opsCircuit (C.locs.drop (ℓ.val + 1))).locs.length := by
        simp only [opsCircuit_locs, List.length_drop]; omega
      simp only [stepKH, hlt, hlt2, dif_neg, not_false_eq_true, ih]

lemma prepTOrderOK_take {n : ℕ} (ops : List (OpH n)) (h : prepTOrderOK ops = true) (m : ℕ) :
    prepTOrderOK (ops.take m) = true := by
  unfold prepTOrderOK at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro k hk
  have hk_lt : k.val < min m ops.length := by simpa [List.length_take] using k.isLt
  have hk_ops : (k : ℕ) < ops.length := by omega
  have htake_k : (ops.take m)[(k : ℕ)] = ops[(k : ℕ)] := List.getElem_take
  rw [htake_k]
  have h1 := h ⟨(k : ℕ), hk_ops⟩ (List.mem_finRange _)
  cases hop : ops[(k : ℕ)] with
  | prepT q =>
    rw [hop] at h1
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h1 ⊢
    intro j hj
    have hj_lt : j.val < min m ops.length := by simpa [List.length_take] using j.isLt
    have hj_ops : (j : ℕ) < ops.length := by omega
    have htake_j : (ops.take m)[(j : ℕ)] = ops[(j : ℕ)] := List.getElem_take
    rw [htake_j]
    exact h1 ⟨(j : ℕ), hj_ops⟩ (List.mem_finRange _)
  | _ => rfl

lemma prepTOrderOK_drop {n : ℕ} (ops : List (OpH n)) (h : prepTOrderOK ops = true) (m : ℕ) :
    prepTOrderOK (ops.drop m) = true := by
  unfold prepTOrderOK at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro k hk
  have hk_lt : k.val < ops.length - m := by simpa [List.length_drop] using k.isLt
  have hk_ops : m + (k : ℕ) < ops.length := by omega
  have hdrop_k : (ops.drop m)[(k : ℕ)] = ops[m + (k : ℕ)] := List.getElem_drop
  rw [hdrop_k]
  have h1 := h ⟨m + (k : ℕ), hk_ops⟩ (List.mem_finRange _)
  cases hop : ops[m + (k : ℕ)] with
  | prepT q =>
    rw [hop] at h1
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h1 ⊢
    intro j hj
    have hj_lt : j.val < ops.length - m := by simpa [List.length_drop] using j.isLt
    have hj_ops : m + (j : ℕ) < ops.length := by omega
    have hdrop_j : (ops.drop m)[(j : ℕ)] = ops[m + (j : ℕ)] := List.getElem_drop
    rw [hdrop_j]
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · right
      have h1' := h1 ⟨m + (j : ℕ), hj_ops⟩ (List.mem_finRange _)
      simp only [decide_eq_false_iff_not, not_lt] at h1'
      rcases h1' with hge | hnot
      · omega
      · exact hnot
    · left; simp only [decide_eq_false_iff_not, not_lt]; omega
  | _ => rfl

lemma cxOkH_take {n : ℕ} (C : CircuitH n) (hC : CXOkH C) (m : ℕ) :
    CXOkH (opsCircuit (C.locs.take m)) :=
  fun op hop c t hct => by
    simp only [opsCircuit_locs] at hop
    exact hC op (List.mem_of_mem_take hop) c t hct

lemma cxOkH_drop {n : ℕ} (C : CircuitH n) (hC : CXOkH C) (m : ℕ) :
    CXOkH (opsCircuit (C.locs.drop m)) :=
  fun op hop c t hct => by
    simp only [opsCircuit_locs] at hop
    exact hC op (List.mem_of_mem_drop hop) c t hct

lemma norm_sum_sq_of_pairwise_zero {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (hun : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  by_cases hex : ∃ i, f i ≠ 0
  · obtain ⟨i0, hi0⟩ := hex
    have hzero : ∀ j ≠ i0, f j = 0 := by
      intro j hj
      by_contra hne
      exact hj (hun j i0 hne hi0)
    rw [Finset.sum_eq_single i0 (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ i0) h)]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hzero j hj])
      (fun h => absurd (Finset.mem_univ i0) h)]
  · push Not at hex
    simp [hex]

private lemma coset_collapse_at_loc {n : ℕ} {E : Type*} [Fintype E]
    (C : CircuitH n) (hC : CXOkH C) (hord : prepTOrderOK C.locs = true)
    (spec : LocCosetSpec) (hk : spec.locIdx < C.locs.length)
    (hcov : ∀ x ∈ paulisOnQubits n C.locs[spec.locIdx].qubits,
      ∃ e ∈ spec.members, e.1 = x.1 ∧ e.2.1 = x.2)
    (hmem : ∀ e ∈ spec.members,
      if _ : e.2.2.1 < spec.reps.length then
        noPrepT (C.locs.take (spec.locIdx + 1)) e.2.2.2 = true ∧
          (iterNH (C.locs.take (spec.locIdx + 1)) (0, e.2.2.2, 0)).1 = e.1 ^^^ spec.reps[e.2.2.1].1 ∧
          (iterNH (C.locs.take (spec.locIdx + 1)) (0, e.2.2.2, 0)).2.1 = e.2.1 ^^^ spec.reps[e.2.2.1].2
      else False)
    (adv : AdversaryH C E) (hadv : adv.Valid) (e0 : E → ℂ) :
    ∃ φ_base : Fin spec.reps.length → E → ℂ,
      runKH C adv ({⟨spec.locIdx, hk⟩} : Finset (LocH C)) (init e0) (spec.locIdx + 1) =
        ∑ m : Fin spec.reps.length,
          Q.lift (pop (toPat n spec.reps[m.val].1) (toPat n spec.reps[m.val].2)
            (irunH C (init0 : Vec n Unit) (spec.locIdx + 1))) (φ_base m) := by
  classical
  set k := spec.locIdx
  set ℓ : LocH C := ⟨k, hk⟩
  set F : Finset (LocH C) := {ℓ}
  set pref := C.locs.take (k + 1)
  set Cpref := opsCircuit pref
  have hCpref : CXOkH Cpref := cxOkH_take C hC (k + 1)
  have hordPref : prepTOrderOK Cpref.locs = true := by
    simp only [Cpref, opsCircuit_locs]; exact prepTOrderOK_take C.locs hord (k + 1)
  have hbefore : runKH C adv F (init e0) k = Q.lift (irunH C init0 k) e0 := by
    rw [init_eq_lift, runKH_singleton_before C adv ℓ (Q.lift init0 e0) k le_rfl, irunH_lift]
  have hA : (adv F ℓ).A = (C.locs.get ℓ).qubits.toFinset := (hadv F ℓ).1
  have hk_act : runKH C adv F (init e0) (k + 1) =
      ∑ a ∈ supported (C.locs.get ℓ).qubits.toFinset,
        ∑ b ∈ supported (C.locs.get ℓ).qubits.toFinset,
          Q.lift (pop a b (irunH C init0 (k + 1))) (expCoef (adv F ℓ) e0 a b) := by
    rw [runKH, hbefore]
    simp only [stepKH, hk, dif_pos]
    rw [if_pos (Finset.mem_singleton_self ℓ)]
    have hsucc : (C.locs.get ℓ).act (Q.lift (irunH C init0 k) e0) =
        Q.lift (irunH C init0 (k + 1)) e0 := by
      rw [OpH.act_lift, irunH_succ, dif_pos hk]
    rw [hsucc, localOp_lift]
    change ∑ d ∈ supported (adv F ℓ).A, _ = _
    rw [hA]
  have hirunPref : irunH C (init0 : Vec n Unit) (k + 1) = irunH Cpref init0 (k + 1) :=
    irunH_take C k (by omega) init0 (k + 1) le_rfl
  have hprefLen : pref.length = k + 1 := by simp [pref]; omega
  have hcollapse : ∀ (a b : Pat n),
      a ∈ supported (C.locs.get ℓ).qubits.toFinset →
      b ∈ supported (C.locs.get ℓ).qubits.toFinset →
      ∃ (m : Fin spec.reps.length) (ph : ZMod 4),
        pop a b (irunH C (init0 : Vec n Unit) (k + 1)) =
          iPow ph • pop (toPat n spec.reps[m.val].1) (toPat n spec.reps[m.val].2)
            (irunH C (init0 : Vec n Unit) (k + 1)) := by
    intro a b ha hb
    obtain ⟨⟨pa, pb⟩, hpab, rfl, rfl⟩ := paulisOnQubits_complete n (C.locs.get ℓ).qubits a b ha hb
    obtain ⟨⟨ea, eb, repIdx, zCert⟩, heMem, hea, heb⟩ := hcov (pa, pb) hpab
    dsimp only at hea heb
    subst hea heb
    have hm1 := hmem (ea, eb, repIdx, zCert) heMem
    split_ifs at hm1 with hrepIdx
    obtain ⟨hzPT, hax, hbz⟩ := hm1
    have hguard : PrepTGuard Cpref (fun _ => 0) (0, toPat n zCert) := by
      apply prepT_unocc_before_of_guard Cpref (prepTOrderOK_sound Cpref hordPref)
        (F := ∅) (fun j => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp [supported]⟩)
      intro m' hm' q' hpt
      have hm'_pref : m' < pref.length := by simpa [Cpref] using hm'
      rw [opsCircuit_get pref m' hm' hm'_pref] at hpt
      exact ⟨rfl, noPrepT_sound pref zCert hzPT m' hm'_pref q' hpt⟩
    have hsh := shiftH Cpref hCpref (fun _ => 0) (0, toPat n zCert) hguard
      (init0 : Vec n Unit) Cpref.locs.length
    have hpop0 : pop (0, toPat n zCert).1 (0, toPat n zCert).2 (init0 : Vec n Unit) = init0 :=
      pop_zero_init (toPat n zCert) (fun _ => (1 : ℂ))
    rw [hpop0] at hsh
    have hfr := frameH_zero_eq Cpref 0 zCert Cpref.locs.length le_rfl
    have htp0 : toPat n 0 = (0 : Pat n) := by funext i; simp [toPat]
    simp only [List.take_length, toPPH, Cpref, opsCircuit_locs, htp0] at hfr
    rw [show Cpref.locs.length = pref.length from by simp [Cpref]] at hsh
    rw [hfr.1, hprefLen] at hsh
    dsimp only at hsh
    change irunH Cpref (init0 : Vec n Unit) (k + 1) = _ at hsh
    rw [hax, hbz, toPat_xor, toPat_xor] at hsh
    rw [hirunPref]
    refine ⟨⟨repIdx, hrepIdx⟩, phaseH Cpref (fun _ => 0) (0, toPat n zCert) (k + 1) +
      z2To4 (dot (toPat n eb) (toPat n ea + toPat n spec.reps[repIdx].1)), ?_⟩
    conv_lhs => rw [hsh]
    rw [pop_smul, pop_pop_z4, smul_smul, iPow_add]
    dsimp only
    rw [← add_assoc, pat_add_self, zero_add, ← add_assoc, pat_add_self, zero_add]
  have hrepsNonempty : 0 < spec.reps.length := by
    obtain ⟨q0, hq0, _⟩ := paulisOnQubits_complete n (C.locs.get ℓ).qubits 0 0
      (zero_supported _) (zero_supported _)
    obtain ⟨e0, he0M, _⟩ := hcov q0 hq0
    have hm0 := hmem e0 he0M
    split_ifs at hm0 with hgt
    omega
  let Aset : Finset (Pat n) := supported (C.locs.get ℓ).qubits.toFinset
  let repIdxOf : Pat n × Pat n → Fin spec.reps.length := fun p =>
    if h : p.1 ∈ Aset ∧ p.2 ∈ Aset then (hcollapse p.1 p.2 h.1 h.2).choose else ⟨0, hrepsNonempty⟩
  let phOf : Pat n × Pat n → ZMod 4 := fun p =>
    if h : p.1 ∈ Aset ∧ p.2 ∈ Aset then (hcollapse p.1 p.2 h.1 h.2).choose_spec.choose else 0
  have hpop_eq : ∀ a ∈ Aset, ∀ b ∈ Aset,
      pop a b (irunH C (init0 : Vec n Unit) (k + 1)) =
        iPow (phOf (a, b)) •
          pop (toPat n spec.reps[(repIdxOf (a, b)).val].1)
            (toPat n spec.reps[(repIdxOf (a, b)).val].2)
            (irunH C (init0 : Vec n Unit) (k + 1)) := by
    intro a ha b hb
    simp only [repIdxOf, phOf, dif_pos (And.intro ha hb)]
    exact (hcollapse a b ha hb).choose_spec.choose_spec
  refine ⟨fun m e => ∑ p ∈ Aset ×ˢ Aset, if repIdxOf p = m then
    iPow (phOf p) * expCoef (adv F ℓ) e0 p.1 p.2 e else 0, ?_⟩
  rw [hk_act, ← Finset.sum_product']
  have hterm : ∀ p ∈ Aset ×ˢ Aset,
      Q.lift (pop p.1 p.2 (irunH C (init0 : Vec n Unit) (k + 1))) (expCoef (adv F ℓ) e0 p.1 p.2) =
        Q.lift (pop (toPat n spec.reps[(repIdxOf p).val].1)
          (toPat n spec.reps[(repIdxOf p).val].2) (irunH C (init0 : Vec n Unit) (k + 1)))
          (fun e => iPow (phOf p) * expCoef (adv F ℓ) e0 p.1 p.2 e) := by
    rintro ⟨pa, pb⟩ hp
    rw [Finset.mem_product] at hp
    have hpop_pa := hpop_eq pa hp.1 pb hp.2
    conv_lhs => rw [hpop_pa]
    funext r e
    simp only [Q.lift, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise (Aset ×ˢ Aset) repIdxOf]
  refine Finset.sum_congr rfl fun m _ => ?_
  funext r e
  simp only [Q.lift, Finset.sum_apply, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : repIdxOf a = m
  · rw [if_pos ha, if_pos ha]
    have hm : (repIdxOf a).val = m.val := congrArg Fin.val ha
    change pop (toPat n spec.reps[(repIdxOf a).val].1)
        (toPat n spec.reps[(repIdxOf a).val].2) (irunH C (init0 : Vec n Unit) (k + 1)) r () *
      (iPow (phOf a) * expCoef (adv F ℓ) e0 a.1 a.2 e) =
      pop (toPat n spec.reps[m.val].1) (toPat n spec.reps[m.val].2)
        (irunH C (init0 : Vec n Unit) (k + 1)) r () *
      (iPow (phOf a) * expCoef (adv F ℓ) e0 a.1 a.2 e)
    simp only [hm]
  · rw [if_neg ha, if_neg ha, mul_zero]

/-- Single-fault soundness at a `LocCosetSpec` location: coset equivalence + orthogonal-syndrome
coset representatives preserve the conditional output distribution identically. -/
theorem condOutDist_eq_ideal_of_locCoset {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true) (synRows outRows certs : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true) (h0 : dec 0 = 0)
    (spec : LocCosetSpec) (hk : spec.locIdx < C.locs.length)
    (hcoset : checkLocCoset n C.locs synRows outRows dec spec = true)
    {E : Type*} [Fintype E] (adv : AdversaryH C E) (hadv : adv.Valid)
    (e0 : E → ℂ) (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) (o : Pat outRows.length) :
    condOutDist C adv ({⟨spec.locIdx, hk⟩} : Finset (LocH C)) e0
      (linearDec synRows outRows dec) o =
      idealDistH C (linearDec synRows outRows dec) o := by
  classical
  set k := spec.locIdx
  set ℓ : LocH C := ⟨k, hk⟩
  set F : Finset (LocH C) := {ℓ}
  set suff := C.locs.drop (k + 1)
  set Csuff := opsCircuit suff
  set D := linearDec synRows outRows dec
  have hCsuff : CXOkH Csuff := cxOkH_drop C hC (k + 1)
  have hordSuff : prepTOrderOK Csuff.locs = true := by
    simp only [Csuff, opsCircuit_locs]; exact prepTOrderOK_drop C.locs hord (k + 1)
  unfold checkLocCoset at hcoset
  rw [dif_pos hk] at hcoset
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcoset
  obtain ⟨⟨⟨hcov, hmem⟩, hrep⟩, hnodup⟩ := hcoset
  have hnodup' : (spec.reps.map fun (a', b') =>
      detBitsN n synRows (iterNH suff (a', b', 0)).1).Nodup := listAllDistinct_sound _ hnodup
  have hcov' : ∀ x ∈ paulisOnQubits n C.locs[spec.locIdx].qubits,
      ∃ e ∈ spec.members, e.1 = x.1 ∧ e.2.1 = x.2 := fun x hx => by
    obtain ⟨e, he, ha, hb⟩ := hcov x hx
    exact ⟨e, he, ha, hb⟩
  have hmem' : ∀ e ∈ spec.members,
      if _ : e.2.2.1 < spec.reps.length then
        noPrepT (C.locs.take (spec.locIdx + 1)) e.2.2.2 = true ∧
          (iterNH (C.locs.take (spec.locIdx + 1)) (0, e.2.2.2, 0)).1 = e.1 ^^^ spec.reps[e.2.2.1].1 ∧
          (iterNH (C.locs.take (spec.locIdx + 1)) (0, e.2.2.2, 0)).2.1 = e.2.1 ^^^ spec.reps[e.2.2.1].2
      else False := fun e he => by
    have hm := hmem e he
    split_ifs with hr
    · rw [dif_pos hr] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
    · rw [dif_neg hr] at hm
      simp at hm
  obtain ⟨φ_base, hk_sum⟩ := coset_collapse_at_loc C hC hord spec hk hcov' hmem' adv hadv e0
  let fa : Fin spec.reps.length → Pat n := fun m =>
    toPat n (iterNH suff (spec.reps[m.val].1, spec.reps[m.val].2, 0)).1
  let fb : Fin spec.reps.length → Pat n := fun m =>
    toPat n (iterNH suff (spec.reps[m.val].1, spec.reps[m.val].2, 0)).2.1
  let φ_fin : Fin spec.reps.length → E → ℂ := fun m e =>
    iPow (toZ4 (iterNH suff (spec.reps[m.val].1, spec.reps[m.val].2, 0)).2.2) * φ_base m e
  have hfinal_eq : finalH C adv F e0 =
      ∑ m : Fin spec.reps.length,
        Q.lift (pop (fa m) (fb m) (irunFinalH C)) (φ_fin m) := by
    unfold finalH
    have hlen_eq : C.locs.length = k + 1 + suff.length := by simp [suff]; omega
    rw [hlen_eq, runKH_singleton_after, hk_sum, irunH_sum_vec]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [irunH_lift]
    have hrep_m := hrep (spec.reps[m.val]) (List.getElem_mem _)
    obtain ⟨⟨hno1, hno2⟩, _⟩ := hrep_m
    have hguardS : PrepTGuard Csuff (fun _ => 0)
        (toPat n spec.reps[m.val].1, toPat n spec.reps[m.val].2) := by
      apply prepT_unocc_before_of_guard Csuff (prepTOrderOK_sound Csuff hordSuff)
        (F := ∅) (fun j => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp [supported]⟩)
      intro j hj q hpt
      have hj_suff : j < suff.length := by simpa [Csuff] using hj
      rw [opsCircuit_get suff j hj hj_suff] at hpt
      exact ⟨noPrepT_sound suff _ hno1 j hj_suff q hpt, noPrepT_sound suff _ hno2 j hj_suff q hpt⟩
    have hshS := shiftH Csuff hCsuff (fun _ => 0)
      (toPat n spec.reps[m.val].1, toPat n spec.reps[m.val].2) hguardS
      (irunH C init0 (k + 1)) Csuff.locs.length
    have hfrS := frameH_zero_eq Csuff spec.reps[m.val].1 spec.reps[m.val].2 Csuff.locs.length le_rfl
    simp only [List.take_length, toPPH, Csuff, opsCircuit_locs] at hfrS
    rw [show Csuff.locs.length = suff.length from by simp [Csuff]] at hshS
    dsimp only at hshS
    rw [hfrS.1, hfrS.2] at hshS
    have hirunFin : irunH Csuff (irunH C init0 (k + 1)) suff.length = irunFinalH C := by
      unfold irunFinalH
      rw [← irunH_drop C k (by omega) init0 suff.length, ← hlen_eq]
    rw [hirunFin] at hshS
    change irunH Csuff (pop (toPat n spec.reps[m.val].1) (toPat n spec.reps[m.val].2)
      (irunH C init0 (k + 1))) suff.length = _ at hshS
    rw [show Csuff = opsCircuit (List.drop (↑ℓ + 1) C.locs) from rfl] at hshS
    rw [hshS]
    funext r e
    simp [Q.lift, Pi.smul_apply, smul_eq_mul, φ_fin, fa, fb]
    ring
  let T : Fin spec.reps.length → Pat n → E → ℂ := fun m r e =>
    pop (fa m) (fb m) (irunFinalH C) r () * φ_fin m e
  have hdisj : ∀ r e m1 m2, T m1 r e ≠ 0 → T m2 r e ≠ 0 → m1 = m2 := by
    intro r e m1 m2 hm1 hm2
    have hir1 : irunFinalH C (r + fa m1) () ≠ 0 := fun h0 => hm1 (by simp [T, pop, h0])
    have hir2 : irunFinalH C (r + fa m2) () ≠ 0 := fun h0 => hm2 (by simp [T, pop, h0])
    have hsyn1 : detBits synRows (r + fa m1) = 0 := by
      rw [← detBits_zero (n := n) synRows]
      apply detBits_congr
      intro w hw
      simp only [dot_zero_right]
      exact detsOKH_sound C hC synRows certs hdet w hw (r + fa m1) hir1
    have hsyn2 : detBits synRows (r + fa m2) = 0 := by
      rw [← detBits_zero (n := n) synRows]
      apply detBits_congr
      intro w hw
      simp only [dot_zero_right]
      exact detsOKH_sound C hC synRows certs hdet w hw (r + fa m2) hir2
    rw [detBits_add] at hsyn1 hsyn2
    have heq12 : detBits synRows (fa m1) = detBits synRows (fa m2) := by
      have ha1 := congrArg (· ^^^ detBits synRows (fa m1)) hsyn1
      have ha2 := congrArg (· ^^^ detBits synRows (fa m2)) hsyn2
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at ha1 ha2
      exact ha1.symm.trans ha2
    have hm_inj : ∀ i j : Fin spec.reps.length,
        detBits synRows (fa i) = detBits synRows (fa j) → i = j := by
      intro i j hij
      apply Fin.ext
      have hlen_map : (spec.reps.map fun (a', b') =>
          detBitsN n synRows (iterNH suff (a', b', 0)).1).length = spec.reps.length := List.length_map _
      apply (hnodup'.getElem_inj_iff (hi := by rw [hlen_map]; exact i.isLt)
        (hj := by rw [hlen_map]; exact j.isLt)).mp
      simp only [List.getElem_map]
      rw [← detBits_toPat (n := n) synRows, ← detBits_toPat (n := n) synRows]
      exact hij
    exact hm_inj m1 m2 heq12
  have hcond_all : ∀ o' : Pat outRows.length, condOutDist C adv F e0 D o' =
      (∑ m : Fin spec.reps.length, ∑ e : E, ‖φ_fin m e‖ ^ 2) * idealDistH C D o' := by
    intro o'
    unfold condOutDist recProbH
    have hterm_r : ∀ r, ∑ e : E, ‖finalH C adv F e0 r e‖ ^ 2 =
        ∑ m : Fin spec.reps.length, (∑ e : E, ‖φ_fin m e‖ ^ 2) *
          ‖irunFinalH C (r + fa m) ()‖ ^ 2 := by
      intro r
      have hf : ∀ e, finalH C adv F e0 r e = ∑ m : Fin spec.reps.length, T m r e := by
        intro e
        rw [hfinal_eq]
        simp [T, Q.lift, Finset.sum_apply]
      have hsq : ∀ e, ‖finalH C adv F e0 r e‖ ^ 2 = ∑ m, ‖T m r e‖ ^ 2 := fun e => by
        rw [hf e]
        exact norm_sum_sq_of_pairwise_zero (fun m => T m r e) (fun m1 m2 h1 h2 => hdisj r e m1 m2 h1 h2)
      rw [Finset.sum_congr rfl (fun e _ => hsq e), Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpop_norm : ∀ e, ‖T m r e‖ ^ 2 = ‖φ_fin m e‖ ^ 2 * ‖irunFinalH C (r + fa m) ()‖ ^ 2 := by
        intro e
        simp only [T, pop, norm_mul, mul_pow]
        have hsgn : ‖(sgn (dot (fb m) (r + fa m)) : ℂ)‖ = 1 := by
          rcases z2_cases (dot (fb m) (r + fa m)) with h | h <;> simp [sgn, h]
        rw [hsgn, one_pow, one_mul, mul_comm]
      rw [Finset.sum_congr rfl (fun e _ => hpop_norm e), ← Finset.sum_mul]
    simp_rw [hterm_r]
    rw [Finset.sum_congr rfl fun r _ => show (if D r = o' then
        ∑ m, (∑ e, ‖φ_fin m e‖ ^ 2) * ‖irunFinalH C (r + fa m) ()‖ ^ 2 else 0) =
        ∑ m, (∑ e, ‖φ_fin m e‖ ^ 2) *
          (if D r = o' then ‖irunFinalH C (r + fa m) ()‖ ^ 2 else 0) from by
        split_ifs <;> simp]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight (fa m))]
    unfold idealDistH
    refine Finset.sum_congr rfl fun r0 _ => ?_
    change (if D (r0 + fa m) = o' then ‖irunFinalH C (r0 + fa m + fa m) ()‖ ^ 2 else 0) =
      (if D r0 = o' then ‖irunFinalH C r0 ()‖ ^ 2 else 0)
    rw [add_assoc, pat_add_self, add_zero]
    by_cases hir0 : irunFinalH C r0 () = 0
    · simp [hir0]
    · have hsyn_r0 : detBits synRows r0 = 0 := by
        rw [← detBits_zero (n := n) synRows]
        apply detBits_congr
        intro w hw
        simp only [dot_zero_right]
        exact detsOKH_sound C hC synRows certs hdet w hw r0 hir0
      have hrep_m := hrep (spec.reps[m.val]) (List.getElem_mem _)
      have hdec_m : dec (detBits synRows (fa m)) = detBits outRows (fa m) := by
        rw [detBits_toPat, detBits_toPat]
        exact hrep_m.2
      have hD_eq : D (r0 + fa m) = D r0 := by
        unfold D linearDec
        congr 1
        conv_rhs => rw [hsyn_r0, h0, Nat.xor_zero]
        rw [detBits_add synRows r0 (fa m), hsyn_r0, Nat.zero_xor, hdec_m, detBits_add,
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [hD_eq]
  have hsum_L : (∑ o' : Pat outRows.length, condOutDist C adv F e0 D o') = 1 :=
    condOutDist_sum_one C hC adv hadv F e0 he0 D
  have hwt1 : (∑ m : Fin spec.reps.length, ∑ e : E, ‖φ_fin m e‖ ^ 2) = 1 := by
    calc (∑ m : Fin spec.reps.length, ∑ e : E, ‖φ_fin m e‖ ^ 2)
        = (∑ m : Fin spec.reps.length, ∑ e : E, ‖φ_fin m e‖ ^ 2) *
            ∑ o' : Pat outRows.length, idealDistH C D o' := by
          rw [idealDistH_sum_one C hC D, mul_one]
      _ = ∑ o' : Pat outRows.length, condOutDist C adv F e0 D o' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o' _ => (hcond_all o').symm
      _ = 1 := hsum_L
  rw [hcond_all o, hwt1, one_mul]

/-- Mixed $t=1$ fault-tolerance theorem combining `chkFHLUTMask` and `checkLocCoset` certificates. -/
theorem ft_of_checksH_t1_cosets {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true) (h0 : dec 0 = 0)
    (specs : List LocCosetSpec)
    (hdp : (chkFHLUTMask n (specs.map LocCosetSpec.locIdx) synRows outRows dec C.locs).1 = true)
    (hcosets : specs.all (checkLocCoset n C.locs synRows outRows dec) = true)
    {p : ℝ} {E : Type*} [Fintype E]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0) :
    tvDist (outDistH C P adv env0 (linearDec synRows outRows dec))
      (idealDistH C (linearDec synRows outRows dec)) ≤
      (C.locs.length.choose 2 : ℝ) * p ^ 2 := by
  set Bad : Finset (Finset (LocH C)) := Finset.univ.filter fun F => 2 ≤ F.card
  set D := linearDec synRows outRows dec
  have heq_good : ∀ F, F ∉ Bad → ∀ o, condOutDist C adv F (env0 F) D o = idealDistH C D o := by
    intro F hF o
    have hF1 : F.card ≤ 1 := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hF
      omega
    by_cases hFe : F = ∅
    · subst hFe
      apply condOutDist_eq_ideal_of_good C hC hord adv hadv ∅ (env0 ∅) (henv ∅) D
      intro σ hσ r0 hr0
      have hσ0 : σ = 0 := funext fun j => by
        by_cases hjl : j < C.locs.length
        · exact (hσ j).1 hjl (Finset.notMem_empty _)
        · exact (hσ j).2.1 (by omega)
      have hU0 : (frameH C σ 0 C.locs.length).1 = 0 := by
        rw [hσ0]
        change (frameH C (fun _ => 0) 0 C.locs.length).1 = 0
        rw [frameH_zero_zero]; rfl
      rw [hU0, add_zero]
    · obtain ⟨ℓ, hℓF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have hℓ_sub : F ⊆ {ℓ} := fun x hx => by
        rw [Finset.mem_singleton]; exact Finset.card_le_one.mp hF1 x hx ℓ hℓF
      have hFeq : F = {ℓ} := Finset.Subset.antisymm hℓ_sub (Finset.singleton_subset_iff.mpr hℓF)
      subst hFeq
      by_cases hskip : ℓ.val ∈ specs.map LocCosetSpec.locIdx
      · rw [List.mem_map] at hskip
        obtain ⟨spec, hspecM, hspecIdx⟩ := hskip
        rw [List.all_eq_true] at hcosets
        have hchk := hcosets spec hspecM
        have hk : spec.locIdx < C.locs.length := hspecIdx ▸ ℓ.isLt
        have hEqℓ : ({ℓ} : Finset (LocH C)) = {⟨spec.locIdx, hk⟩} := by
          ext x; simp [Fin.ext_iff, hspecIdx]
        rw [hEqℓ]
        exact condOutDist_eq_ideal_of_locCoset C hC hord synRows outRows certs dec hdet h0
          spec hk hchk adv hadv (env0 _) (henv _) o
      · apply condOutDist_eq_ideal_of_good C hC hord adv hadv {ℓ} (env0 {ℓ}) (henv {ℓ}) D
        intro σ hσ r0 hr0
        have hsyn_r0 : detBits synRows r0 = 0 := by
          rw [← detBits_zero (n := n) synRows]
          apply detBits_congr
          intro w hw
          simp only [dot_zero_right]
          exact detsOKH_sound C hC synRows certs hdet w hw r0 hr0
        set U := (frameH C σ 0 C.locs.length).1
        obtain ⟨k, hk⟩ := ℓ
        have hσeq : σ = fun j => if j = k then σ k else 0 := by
          funext j
          by_cases hj : j = k
          · simp [hj]
          · rw [if_neg hj]
            by_cases hjl : j < C.locs.length
            · apply (hσ j).1 hjl
              intro hmem
              simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
              exact hj hmem
            · exact (hσ j).2.1 (by omega)
        obtain ⟨hs1, hs2⟩ := (hσ k).2.2 hk
        have hU : U = (propPatH (C.locs.drop (k + 1)) (σ k)).1 := by
          simp only [U]
          rw [hσeq]
          have := propFromH_eq_pat C k hk (σ k)
          unfold propFromH at this
          rw [this]; simp
        have hdec_eq : dec (detBits synRows U) = detBits outRows U := by
          rw [hU]
          exact chkFHLUTMask_sound n (specs.map LocCosetSpec.locIdx) synRows outRows dec C.locs hC
            hdp k hk hskip (σ k).1 (σ k).2
            (fun j hj => by
              simp only [supported, mem_filter, mem_univ, true_and] at hs1
              exact hs1 j (by simpa using hj))
            (fun j hj => by
              simp only [supported, mem_filter, mem_univ, true_and] at hs2
              exact hs2 j (by simpa using hj))
        unfold D linearDec
        congr 1
        conv_rhs => rw [hsyn_r0, h0, Nat.xor_zero]
        rw [detBits_add synRows r0 U, hsyn_r0, Nat.zero_xor, hdec_eq, detBits_add,
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact (tvDist_le_pr_of_eq_good C hC P hPlaw adv hadv env0 henv D Bad heq_good).trans
    (pr_pairBad_le C P hPlaw hLS)

end CosetDP

/-! ## Born `(1/2, 1/2)` symmetry theorem (`born_half_of_sym`) -/

section BornSymmetry

/-- Certifies exact `(1/2, 1/2)` Born distribution on output bit `0` via an initial-`Z`
logical symmetry certificate `cert_sym`, while fixing output bits `1..` to `0`. -/
theorem born_half_of_sym {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs fixedCerts : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true) (h0 : dec 0 = 0)
    (houtLen : 1 ≤ outRows.length)
    (hfixed : detsOKH C.locs (outRows.drop 1) fixedCerts = true)
    (cert_sym : ℕ)
    (hnoPT : noPrepT C.locs cert_sym = true)
    (hsym : (let r := iterNH C.locs (0, cert_sym, 0)
        detBitsN n synRows r.1 == 0 && detBitsN n outRows r.1 == 1) = true) :
    let D := linearDec synRows outRows dec
    idealDistH C D 0 = (1 / 2 : ℝ) ∧ idealDistH C D (toPat outRows.length 1) = (1 / 2 : ℝ) := by
  classical
  set D := linearDec synRows outRows dec
  simp only [Bool.and_eq_true, beq_iff_eq] at hsym
  obtain ⟨hsym_syn, hsym_out⟩ := hsym
  set ax := toPat n (iterNH C.locs (0, cert_sym, 0)).1
  set bx := toPat n (iterNH C.locs (0, cert_sym, 0)).2.1
  have hguard : PrepTGuard C (fun _ => 0) (0, toPat n cert_sym) := by
    apply prepT_unocc_before_of_guard C (prepTOrderOK_sound C hord)
      (F := ∅) (fun j => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp [supported]⟩)
    intro k hk q hpt
    exact ⟨rfl, noPrepT_sound C.locs cert_sym hnoPT k hk q hpt⟩
  have hsh := shiftH C hC (fun _ => 0) (0, toPat n cert_sym) hguard
    (init0 : Vec n Unit) C.locs.length
  have hpop0 : pop (0, toPat n cert_sym).1 (0, toPat n cert_sym).2 (init0 : Vec n Unit) = init0 :=
    pop_zero_init (toPat n cert_sym) (fun _ => (1 : ℂ))
  rw [hpop0] at hsh
  have hfr := frameH_zero_eq C 0 cert_sym C.locs.length le_rfl
  have htp0 : toPat n 0 = (0 : Pat n) := by funext i; simp [toPat]
  simp only [List.take_length, toPPH, htp0] at hfr
  rw [hfr.1] at hsh
  have hnorm_sym : ∀ r : Pat n, ‖irunFinalH C (r + ax) ()‖ ^ 2 = ‖irunFinalH C r ()‖ ^ 2 := by
    intro r
    have hpt := congrFun (congrFun hsh r) ()
    change irunFinalH C r () = _ at hpt
    dsimp only at hpt
    rw [hpt]
    simp only [pop, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have hp1 : ‖iPow (phaseH C (fun _ => 0) (0, toPat n cert_sym) C.locs.length)‖ = 1 :=
      norm_iPow _
    have hs1 : ‖(sgn (dot bx (r + ax)) : ℂ)‖ = 1 := by
      rcases z2_cases (dot bx (r + ax)) with h | h <;> simp [sgn, h]
    rw [hp1, hs1, one_pow, one_mul, one_mul]
    rfl
  have hsupp_zero_drop1 : ∀ r, irunFinalH C r () ≠ 0 →
      ∀ i : Fin outRows.length, 1 ≤ i.val → D r i = 0 := by
    intro r hr i hi
    have hsyn_r : detBits synRows r = 0 := by
      rw [← detBits_zero (n := n) synRows]
      apply detBits_congr
      intro w hw
      simp only [dot_zero_right]
      exact detsOKH_sound C hC synRows certs hdet w hw r hr
    unfold D linearDec
    rw [hsyn_r, h0, Nat.xor_zero]
    rw [toPat_testBit_detBits outRows r i.val i.isLt]
    have hmem : outRows[i.val] ∈ outRows.drop 1 := by
      have hi_drop : i.val - 1 < (outRows.drop 1).length := by simp; omega
      have hget : (outRows.drop 1)[i.val - 1] = outRows[1 + (i.val - 1)] := List.getElem_drop
      have hidx : 1 + (i.val - 1) = i.val := by omega
      have hm := List.getElem_mem hi_drop
      rw [hget] at hm
      simpa [hidx] using hm
    have hdot := detsOKH_sound C hC (outRows.drop 1) fixedCerts hfixed _ hmem r hr
    simp [hdot]
  have htwo : ∀ r, irunFinalH C r () ≠ 0 → D r = 0 ∨ D r = toPat outRows.length 1 := by
    intro r hr
    have hrest := hsupp_zero_drop1 r hr
    by_cases h0bit : D r ⟨0, houtLen⟩ = 0
    · left
      funext i
      cases i with | mk iv hi =>
      cases iv with
      | zero => exact h0bit
      | succ j => exact hrest ⟨j + 1, hi⟩ (Nat.le_add_left 1 j)
    · right
      funext i
      cases i with | mk iv hi =>
      cases iv with
      | zero =>
        rcases z2_cases (D r ⟨0, houtLen⟩) with hz | ho
        · exact absurd hz h0bit
        · rw [ho]; simp [toPat]
      | succ j =>
        rw [hrest ⟨j + 1, hi⟩ (Nat.le_add_left 1 j)]
        have htb1 : (1 : ℕ).testBit (j + 1) = false := by rw [Nat.testBit_succ]; simp
        simp [toPat, htb1]
  have hD_add : ∀ r, irunFinalH C r () ≠ 0 →
      D (r + ax) = D r + toPat outRows.length 1 := by
    intro r hr
    have hsyn_r : detBits synRows r = 0 := by
      rw [← detBits_zero (n := n) synRows]
      apply detBits_congr
      intro w hw
      simp only [dot_zero_right]
      exact detsOKH_sound C hC synRows certs hdet w hw r hr
    have hsyn_ax : detBits synRows ax = 0 := by
      rw [detBits_toPat]; exact hsym_syn
    have hout_ax : detBits outRows ax = 1 := by
      rw [detBits_toPat]; exact hsym_out
    unfold D linearDec
    conv_rhs => rw [hsyn_r, h0, Nat.xor_zero]
    rw [detBits_add synRows r ax, hsyn_r, hsyn_ax, Nat.xor_zero, h0, Nat.xor_zero,
      detBits_add outRows r ax, hout_ax, toPat_xor]
  have heq_half : idealDistH C D 0 = idealDistH C D (toPat outRows.length 1) := by
    unfold idealDistH
    rw [← Equiv.sum_comp (Equiv.addRight ax)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : irunFinalH C r () = 0
    · have hr2 : irunFinalH C (r + ax) () = 0 := by
        have hns := hnorm_sym r
        rw [hr, norm_zero, zero_pow two_ne_zero] at hns
        have hsq0 : ‖irunFinalH C (r + ax) ()‖ ^ 2 = 0 := hns
        rw [sq_eq_zero_iff, norm_eq_zero] at hsq0
        exact hsq0
      simp [hr, hr2]
    · change (if D (r + ax) = 0 then ‖irunFinalH C (r + ax) ()‖ ^ 2 else 0) =
        (if D r = toPat outRows.length 1 then ‖irunFinalH C r ()‖ ^ 2 else 0)
      rw [hD_add r hr, hnorm_sym r]
      have hiff : (D r + toPat outRows.length 1 = 0) ↔ (D r = toPat outRows.length 1) := by
        constructor
        · intro h
          have h1 := congrArg (· + toPat outRows.length 1) h
          simpa [add_assoc, pat_add_self] using h1
        · intro h
          rw [h, pat_add_self]
      by_cases hc : D r = toPat outRows.length 1
      · rw [hiff.mpr hc, hc]; simp
      · have hnc : D r + toPat outRows.length 1 ≠ 0 := fun h => hc (hiff.mp h)
        simp [hc, hnc]
  have hother0 : ∀ o : Pat outRows.length, o ≠ 0 → o ≠ toPat outRows.length 1 →
      idealDistH C D o = 0 := by
    intro o ho0 ho1
    unfold idealDistH
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : irunFinalH C r () = 0
    · simp [hr]
    · rcases htwo r hr with h0' | h1'
      · simp [h0', Ne.symm ho0]
      · simp [h1', Ne.symm ho1]
  have hne01 : (0 : Pat outRows.length) ≠ toPat outRows.length 1 := by
    intro heq
    have h0' := congrFun heq ⟨0, houtLen⟩
    simp [toPat] at h0'
  have hsum1 : idealDistH C D 0 + idealDistH C D (toPat outRows.length 1) = 1 := by
    have htot := idealDistH_sum_one C hC D
    rw [← htot]
    rw [Finset.sum_eq_add (0 : Pat outRows.length) (toPat outRows.length 1) hne01
      (fun o _ ⟨ho0, ho1⟩ => hother0 o ho0 ho1)
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
  constructor <;> linarith

end BornSymmetry

/-! ## Non-vacuity under `Q.bern p` (`0 < p < 1`) -/

section NonVacH

/-- Prescribed Paulis `(τ ℓ).1, (τ ℓ).2` on `F0`, identity elsewhere, lifted to `AdversaryH C E`. -/
noncomputable def pauliAdvH {n : ℕ} (C : CircuitH n) (E : Type*) [DecidableEq E]
    (F0 : Finset (LocH C)) (τ : LocH C → Pat n × Pat n) : AdversaryH C E :=
  fun F ℓ => pauliOp (C.locs.get ℓ).qubits.toFinset
    (if F = F0 then (τ ℓ).1 else 0) (if F = F0 then (τ ℓ).2 else 0)

lemma pauliAdvH_valid {n : ℕ} (C : CircuitH n) (E : Type*) [Fintype E] [DecidableEq E]
    (F0 : Finset (LocH C)) (τ : LocH C → Pat n × Pat n)
    (hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset) :
    (pauliAdvH C E F0 τ).Valid := by
  intro F ℓ
  refine ⟨rfl, ?_⟩
  unfold pauliAdvH
  split_ifs
  · exact pauliOp_isometric (hτ ℓ).1 (hτ ℓ).2
  · exact pauliOp_isometric (zero_supported _) (zero_supported _)

def insOfH {n : ℕ} (C : CircuitH n) (F0 : Finset (LocH C)) (τ : LocH C → Pat n × Pat n) :
    ℕ → Pat n × Pat n :=
  fun k => if h : k < C.locs.length then (if (⟨k, h⟩ : LocH C) ∈ F0 then τ ⟨k, h⟩ else 0) else 0

lemma runKH_pauliAdvH {n : ℕ} (C : CircuitH n) {E : Type*} [Fintype E] [DecidableEq E]
    (F0 : Finset (LocH C)) (τ : LocH C → Pat n × Pat n)
    (hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset)
    (ψ0 : Vec n E) (k : ℕ) :
    runKH C (pauliAdvH C E F0 τ) F0 ψ0 k = prunH C (insOfH C F0 τ) ψ0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runKH]
    simp only [stepKH, prunH]
    split_ifs with h hF
    · rw [ih]
      simp only [pauliAdvH, if_true]
      rw [pauliOp_act (hτ _).1 (hτ _).2]
      simp [insOfH, h, hF]
    · rw [ih]; simp [insOfH, h, hF, pop_zero]
    · exact ih

/-- Checks a 2-fault pair `(k1, a1, b1), (k2, a2, b2)` corrupting a deterministic-zero output row
starting at index `fixedOffset` (`fixedRows = outRows.drop fixedOffset`). -/
def checkBadPairWitness (n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (fixedOffset : ℕ) (ops : List (OpH n)) (k1 a1 b1 k2 a2 b2 : ℕ) : Bool :=
  if hk1 : k1 < ops.length then
    if hk2 : k2 < ops.length then
      k1 != k2 &&
      maskInQubits n (ops[k1]).qubits a1 &&
      maskInQubits n (ops[k1]).qubits b1 &&
      maskInQubits n (ops[k2]).qubits a2 &&
      maskInQubits n (ops[k2]).qubits b2 &&
      (let f1 := (iterNH (ops.drop (k1 + 1)) (a1, b1, 0)).1
       let f2 := (iterNH (ops.drop (k2 + 1)) (a2, b2, 0)).1
       let fsum := f1 ^^^ f2
       let outVal := detBitsN n outRows fsum ^^^ dec (detBitsN n synRows fsum)
       ((List.range outRows.length).drop fixedOffset).any fun idx => outVal.testBit idx)
    else false
  else false

/-- Unified non-vacuity: a bad 2-fault witness `(k1, k2)` yields `0 < tvDist` under `Q.bern p`. -/
theorem tvDist_pos_of_bad_pair {n : ℕ} (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs fixedCerts : List ℕ) (dec : ℕ → ℕ) (fixedOffset : ℕ)
    (hdet : detsOKH C.locs synRows certs = true) (h0 : dec 0 = 0)
    (hfixed : detsOKH C.locs (outRows.drop fixedOffset) fixedCerts = true)
    (k1 a1 b1 k2 a2 b2 : ℕ)
    (hw : checkBadPairWitness n synRows outRows dec fixedOffset C.locs k1 a1 b1 k2 a2 b2 = true)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (adv : AdversaryH C Unit) (env0 : Finset (LocH C) → Unit → ℂ),
      adv.Valid ∧ EnvNormalizedH env0 ∧
        0 < tvDist (outDistH C (Q.bern p) adv env0 (linearDec synRows outRows dec))
          (idealDistH C (linearDec synRows outRows dec)) := by
  classical
  unfold checkBadPairWitness at hw
  split_ifs at hw with hk1 hk2
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨⟨hkne, ha1⟩, hb1⟩, ha2⟩, hb2⟩, ⟨badIdx, hbadMem, hbadBit⟩⟩
  have hbadRange : badIdx < outRows.length ∧ fixedOffset ≤ badIdx := by
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hbadMem
    have hdl : ((List.range outRows.length).drop fixedOffset).length =
        (List.range outRows.length).length - fixedOffset := List.length_drop
    rw [List.getElem_drop, List.getElem_range] at hbj
    rw [hdl, List.length_range] at hj
    omega
  set ℓ1 : LocH C := ⟨k1, hk1⟩
  set ℓ2 : LocH C := ⟨k2, hk2⟩
  have hℓne : ℓ1 ≠ ℓ2 := fun h => hkne (congrArg Fin.val h)
  set F0 : Finset (LocH C) := {ℓ1, ℓ2}
  let τ : LocH C → Pat n × Pat n := fun ℓ =>
    if ℓ = ℓ1 then (toPat n a1, toPat n b1)
    else if ℓ = ℓ2 then (toPat n a2, toPat n b2)
    else 0
  have hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset := by
    intro ℓ
    simp only [τ]
    split_ifs with h1 h2
    · subst h1
      constructor <;> simp only [supported, mem_filter, mem_univ, true_and, List.mem_toFinset]
      · exact maskInQubits_sound n _ a1 ha1
      · exact maskInQubits_sound n _ b1 hb1
    · subst h2
      constructor <;> simp only [supported, mem_filter, mem_univ, true_and, List.mem_toFinset]
      · exact maskInQubits_sound n _ a2 ha2
      · exact maskInQubits_sound n _ b2 hb2
    · exact ⟨zero_supported _, zero_supported _⟩
  set adv := pauliAdvH C Unit F0 τ
  set env0 : Finset (LocH C) → Unit → ℂ := fun _ _ => 1
  have hadv : adv.Valid := pauliAdvH_valid C Unit F0 τ hτ
  have henv : EnvNormalizedH env0 := fun F => by simp [env0]
  refine ⟨adv, env0, hadv, henv, ?_⟩
  set D := linearDec synRows outRows dec
  set σ := insOfH C F0 τ
  set U := (frameH C σ 0 C.locs.length).1
  have hU_eq : U = toPat n ((iterNH (C.locs.drop (k1 + 1)) (a1, b1, 0)).1 ^^^
      (iterNH (C.locs.drop (k2 + 1)) (a2, b2, 0)).1) := by
    let σ1 : ℕ → Pat n × Pat n := fun j => if j = k1 then τ ℓ1 else 0
    let σ2 : ℕ → Pat n × Pat n := fun j => if j = k2 then τ ℓ2 else 0
    have hσ_decomp : σ = σ1 + σ2 := by
      funext j
      unfold σ insOfH
      simp only [σ1, σ2, Pi.add_apply]
      by_cases hjl : j < C.locs.length
      · simp only [hjl, dif_pos]
        by_cases hj1 : j = k1
        · subst hj1
          have hmem : (⟨j, hjl⟩ : LocH C) ∈ F0 := by simp [F0, ℓ1]
          simp [hmem, hkne, ℓ1]
        · by_cases hj2 : j = k2
          · subst hj2
            have hmem : (⟨j, hjl⟩ : LocH C) ∈ F0 := by simp [F0, ℓ2]
            simp [hmem, hj1, ℓ2]
          · have hnot : (⟨j, hjl⟩ : LocH C) ∉ F0 := by
              simp [F0, ℓ1, ℓ2, Fin.ext_iff, hj1, hj2]
            simp [hnot, hj1, hj2]
      · simp [hjl, show j ≠ k1 by omega, show j ≠ k2 by omega]
    simp only [U]
    rw [hσ_decomp, show (0 : Pat n × Pat n) = 0 + 0 from (add_zero _).symm, frameH_add]
    have hp1 : frameH C σ1 0 C.locs.length = propFromH C k1 (τ ℓ1) := rfl
    have hp2 : frameH C σ2 0 C.locs.length = propFromH C k2 (τ ℓ2) := rfl
    rw [hp1, hp2, propFromH_eq_pat C k1 hk1 (τ ℓ1), propFromH_eq_pat C k2 hk2 (τ ℓ2)]
    simp only [τ, if_true, if_neg hℓne.symm]
    rw [propPatH_eq_toPPH, propPatH_eq_toPPH, toPat_xor]
    rfl
  obtain ⟨r0, hr0⟩ : ∃ r0 : Pat n, irunFinalH C r0 () ≠ 0 := by
    by_contra h
    push Not at h
    have h0n : nsq (irunFinalH C) = 0 := by unfold nsq; simp [h]
    rw [nsq_irunFinalH C hC] at h0n
    exact one_ne_zero h0n
  have hAllowed : AllowedH C F0 σ := by
    intro k
    refine ⟨fun h hnot => by simp [σ, insOfH, h, hnot],
      fun h => by simp [σ, insOfH, show ¬ k < C.locs.length by omega], fun h => ?_⟩
    simp only [σ, insOfH, h, dif_pos]
    split_ifs
    · exact hτ ⟨k, h⟩
    · exact ⟨zero_supported _, zero_supported _⟩
  have hguard : PrepTGuard C σ 0 :=
    prepT_unocc_before_of_guard C (prepTOrderOK_sound C hord) hAllowed (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hsh := shiftH C hC σ 0 hguard (init0 : Vec n Unit) C.locs.length
  rw [show pop (0 : Pat n × Pat n).1 (0 : Pat n × Pat n).2 (init0 : Vec n Unit) = init0 from pop_zero init0] at hsh
  have hamp : prunH C σ (init0 : Vec n Unit) C.locs.length (r0 + U) () ≠ 0 := by
    rw [hsh]
    simp only [pop, Pi.smul_apply, smul_eq_mul]
    rw [show r0 + U + (frameH C σ 0 C.locs.length).1 = r0 from by
      simp only [U]; rw [add_assoc, pat_add_self, add_zero]]
    exact mul_ne_zero (iPow_ne_zero _) (mul_ne_zero (sgn_ne_zero _) hr0)
  have hdrop_mem : outRows[badIdx] ∈ outRows.drop fixedOffset := by
    have hi_drop : badIdx - fixedOffset < (outRows.drop fixedOffset).length := by
      simp; omega
    have hget : (outRows.drop fixedOffset)[badIdx - fixedOffset] = outRows[fixedOffset + (badIdx - fixedOffset)] :=
      List.getElem_drop
    have hidx : fixedOffset + (badIdx - fixedOffset) = badIdx := by omega
    have hm := List.getElem_mem hi_drop
    rw [hget] at hm
    simpa [hidx] using hm
  have hsyn_r0 : detBits synRows r0 = 0 := by
    rw [← detBits_zero (n := n) synRows]
    apply detBits_congr
    intro w hw
    simp only [dot_zero_right]
    exact detsOKH_sound C hC synRows certs hdet w hw r0 hr0
  have hout_r0_bit : (detBits outRows r0).testBit badIdx = false := by
    have hb := toPat_testBit_detBits outRows r0 badIdx hbadRange.1
    have hdot := detsOKH_sound C hC (outRows.drop fixedOffset) fixedCerts hfixed _ hdrop_mem r0 hr0
    simp only [toPat_apply, hdot] at hb
    cases htb : (detBits outRows r0).testBit badIdx
    · rfl
    · simp [htb] at hb
  set fsum := (iterNH (C.locs.drop (k1 + 1)) (a1, b1, 0)).1 ^^^
    (iterNH (C.locs.drop (k2 + 1)) (a2, b2, 0)).1
  set o_bad : Pat outRows.length := D (r0 + U)
  have ho_bad_bit : o_bad ⟨badIdx, hbadRange.1⟩ = 1 := by
    unfold o_bad D linearDec
    rw [detBits_add synRows r0 U, hsyn_r0, Nat.zero_xor, detBits_add outRows r0 U]
    have hU_syn : detBits synRows U = detBitsN n synRows fsum := by rw [hU_eq, detBits_toPat]
    have hU_out : detBits outRows U = detBitsN n outRows fsum := by rw [hU_eq, detBits_toPat]
    rw [hU_syn, hU_out, Nat.xor_assoc]
    simp only [toPat_apply, Nat.testBit_xor, hout_r0_bit, Bool.false_bne, hbadBit, if_true]
  have hideal_zero : idealDistH C D o_bad = 0 := by
    unfold idealDistH
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : irunFinalH C r () = 0
    · simp [hr]
    · have hne_o : D r ≠ o_bad := by
        intro heq
        have hbit_r := congrFun heq ⟨badIdx, hbadRange.1⟩
        rw [ho_bad_bit] at hbit_r
        have hsyn_r : detBits synRows r = 0 := by
          rw [← detBits_zero (n := n) synRows]
          apply detBits_congr
          intro w hw
          simp only [dot_zero_right]
          exact detsOKH_sound C hC synRows certs hdet w hw r hr
        have hb : (D r) ⟨badIdx, hbadRange.1⟩ = 0 := by
          unfold D linearDec
          rw [hsyn_r, h0, Nat.xor_zero, toPat_testBit_detBits outRows r badIdx hbadRange.1]
          have hdot := detsOKH_sound C hC (outRows.drop fixedOffset) fixedCerts hfixed _ hdrop_mem r hr
          simp [hdot]
        rw [hb] at hbit_r
        exact zero_ne_one hbit_r
      simp [hne_o]
  have hout_pos : 0 < outDistH C (Q.bern p) adv env0 D o_bad := by
    unfold outDistH
    have hbern_pos : 0 < Q.bern p F0 := by
      unfold Q.bern
      have : 0 < 1 - p := by linarith
      positivity
    have hcond_pos : 0 < condOutDist C adv F0 (env0 F0) D o_bad := by
      unfold condOutDist
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun r => if D r = o_bad then recProbH C adv F0 (env0 F0) r else 0)
        (fun r _ => by
          dsimp only
          split_ifs with h
          · exact Finset.sum_nonneg fun e _ => by positivity
          · exact le_rfl)
        (Finset.mem_univ (r0 + U)))
      simp only [o_bad, if_true]
      unfold recProbH finalH
      have henv1 : (init (env0 F0) : Vec n Unit) = (init0 : Vec n Unit) := rfl
      rw [henv1, runKH_pauliAdvH C F0 τ hτ]
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      exact sq_pos_of_ne_zero (by simpa [σ] using hamp)
    have hterm_pos : 0 < Q.bern p F0 * condOutDist C adv F0 (env0 F0) D o_bad :=
      mul_pos hbern_pos hcond_pos
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun F => Q.bern p F * condOutDist C adv F (env0 F) D o_bad)
      (fun F _ => mul_nonneg (Q.bern_nonneg hp0.le hp1.le F) (condOutDist_nonneg C adv F (env0 F) D o_bad))
      (Finset.mem_univ F0))
  unfold tvDist
  have hsingle : |outDistH C (Q.bern p) adv env0 D o_bad - idealDistH C D o_bad| ≤
      ∑ o, |outDistH C (Q.bern p) adv env0 D o - idealDistH C D o| :=
    Finset.single_le_sum (f := fun o => |outDistH C (Q.bern p) adv env0 D o - idealDistH C D o|)
      (fun o _ => abs_nonneg _) (Finset.mem_univ o_bad)
  rw [hideal_zero, sub_zero, abs_of_pos hout_pos] at hsingle
  linarith

end NonVacH

/-! ## Fast $O(|C|)$ Pure-Bitmask Structural & Detector Checkers -/

section FastCheckers

/-- Bitmask of all qubits touched by `op`. -/
def opMask {n : ℕ} : OpH n → ℕ
  | .cx c t => (2 ^ c.val) ||| (2 ^ t.val)
  | .prepZ q | .prepX q | .prepT q | .hGate q | .sGate q | .sdgGate q
    | .xGate q | .zGate q | .idle q | .measZ q | .measX q => 2 ^ q.val

lemma testBit_opMask {n : ℕ} (op : OpH n) (q : Fin n) :
    (opMask op).testBit q.val = true ↔ q ∈ op.qubits := by
  cases op with
  | cx c t =>
    simp only [opMask, OpH.qubits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    constructor <;> rintro (h | h)
    · left; exact h.symm
    · right; exact h.symm
    · left; exact h.symm
    · right; exact h.symm
  | _ =>
    simp only [opMask, OpH.qubits, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton,
      Fin.ext_iff]
    exact eq_comm

private lemma testBit_foldl_or {α : Type*} (l : List α) (g : α → ℕ) (acc i : ℕ) :
    (l.foldl (fun m x => m ||| g x) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ x ∈ l, (g x).testBit i = true := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨y, hy, hgy⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨x, Or.inl rfl, h2⟩
      · exact Or.inr ⟨y, Or.inr hy, hgy⟩
    · rintro (h1 | ⟨y, rfl | hy, hgy⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hgy)
      · exact Or.inr ⟨y, hy, hgy⟩

/-- Single-pass `prepTOrder` checker using a `Nat` bitmask of seen qubits. -/
def fastPrepTOrder {n : ℕ} : List (OpH n) → ℕ → Bool
  | [], _ => true
  | .prepT q :: rest, seen => !(seen.testBit q.val) && fastPrepTOrder rest (seen ||| 2 ^ q.val)
  | op :: rest, seen => fastPrepTOrder rest (seen ||| opMask op)

private lemma fastPrepTOrder_aux {n : ℕ} (ops : List (OpH n)) (seen : ℕ)
    (h : fastPrepTOrder ops seen = true) :
    ∀ k (hk : k < ops.length) q, ops[k] = .prepT q →
      seen.testBit q.val = false ∧ ∀ j < k, ∀ hj : j < ops.length, q ∉ ops[j].qubits := by
  induction ops generalizing seen with
  | nil => intro k hk; simp at hk
  | cons op rest ih =>
    intro k hk q hprep
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hprep
      rw [hprep] at h
      simp only [fastPrepTOrder, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨h.1, fun j hj => by omega⟩
    | succ k' =>
      simp only [List.getElem_cons_succ] at hprep
      have hk' : k' < rest.length := by simp at hk; omega
      have hrec : fastPrepTOrder rest (seen ||| opMask op) = true := by
        cases op <;> simp only [fastPrepTOrder, Bool.and_eq_true] at h <;>
          first | exact h | exact h.2
      obtain ⟨hseen', hj'⟩ := ih (seen ||| opMask op) hrec k' hk' q hprep
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hseen'
      refine ⟨hseen'.1, fun j hjLT hjLen => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [← testBit_opMask]
        simp [hseen'.2]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact hj' j' (by omega) (by omega)

/-- Soundness of `fastPrepTOrder` relative to `prepTOrderOK`. -/
lemma fastPrepTOrder_sound {n : ℕ} (ops : List (OpH n)) (h : fastPrepTOrder ops 0 = true) :
    prepTOrderOK ops = true := by
  unfold prepTOrderOK
  rw [List.all_eq_true]
  intro k hk
  cases hop : ops[k.val] with
  | prepT q =>
    rw [List.all_eq_true]
    intro j hj
    by_cases hjk : j.val < k.val
    · have hnot := (fastPrepTOrder_aux ops 0 h k.val k.isLt q hop).2 j.val hjk j.isLt
      simp [hjk, hnot]
    · simp [hjk]
  | _ => rfl

/-- Bitmask of all qubits prepared by `.prepT` in `ops`. -/
def prepTMask {n : ℕ} (ops : List (OpH n)) : ℕ :=
  ops.foldl (fun acc op => acc ||| (if op.isPrepT then opMask op else 0)) 0

/-- $O(|L| + |rows| \cdot |L|)$ detector verifier replacing `prepTOrderOK` and per-row `.prepT` scans. -/
def fastDetsOKH {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ) : Bool :=
  fastPrepTOrder L 0 &&
  rows.length == certs.length &&
  let pt := prepTMask L
  (rows.zip certs).all fun wb =>
    ((wb.2 &&& pt) == 0) &&
    let st := iterNH L (0, wb.2, 0)
    st.1 == 0 && st.2.1 == wb.1 && st.2.2 == 0

/-- Soundness of `fastDetsOKH` relative to `detsOKH`. -/
lemma fastDetsOKH_sound {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ)
    (h : fastDetsOKH L rows certs = true) : detsOKH L rows certs = true := by
  unfold fastDetsOKH at h
  unfold detsOKH
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h ⊢
  rcases h with ⟨⟨hord, hlen⟩, hall⟩
  refine ⟨⟨fastPrepTOrder_sound L hord, hlen⟩, fun wb hwb => ?_⟩
  rcases hall wb hwb with ⟨hand, ⟨hst1, hst2⟩, hst3⟩
  refine ⟨fun op hop => ?_, ⟨hst1, hst2⟩, hst3⟩
  match op with
  | .prepT q =>
    have hbit : (wb.2 &&& prepTMask L).testBit q.val = false := by rw [hand]; simp
    have hpt : (prepTMask L).testBit q.val = true := by
      unfold prepTMask
      rw [testBit_foldl_or]
      right
      refine ⟨OpH.prepT q, hop, ?_⟩
      simp [OpH.isPrepT, opMask]
    have hbit : (wb.2 &&& prepTMask L).testBit q.val = false := by rw [hand, Nat.zero_testBit]
    rw [Nat.testBit_and, hpt, Bool.and_true] at hbit
    simpa using hbit
  | .prepZ _ | .prepX _ | .hGate _ | .sGate _ | .sdgGate _ | .xGate _ | .zGate _
    | .cx _ _ | .idle _ | .measZ _ | .measX _ => rfl

def prepMaskTk {n : ℕ} (tk : List (OpH n)) : ℕ :=
  tk.foldl (fun acc op => acc ||| (if op.isPrep then opMask op else 0)) 0

def measMaskTk {n : ℕ} (tk : List (OpH n)) : ℕ :=
  tk.foldl (fun acc op => acc ||| (if op.isMeas then opMask op else 0)) 0

def touchMaskTk {n : ℕ} (tk : List (OpH n)) : ℕ :=
  tk.foldl (fun acc op => acc ||| opMask op) 0

private lemma testBit_prepMaskTk {n : ℕ} (tk : List (OpH n)) (q : Fin n) :
    (prepMaskTk tk).testBit q.val = true ↔ ∃ op ∈ tk, op.isPrep = true ∧ q ∈ op.qubits := by
  unfold prepMaskTk
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨op, hop, hbit⟩
    cases hp : op.isPrep
    · simp [hp] at hbit
    · exact ⟨op, hop, hp, (testBit_opMask op q).mp (by simpa [hp] using hbit)⟩
  · rintro ⟨op, hop, hp, hq⟩
    exact ⟨op, hop, by simp [hp, (testBit_opMask op q).mpr hq]⟩

private lemma testBit_measMaskTk {n : ℕ} (tk : List (OpH n)) (q : Fin n) :
    (measMaskTk tk).testBit q.val = true ↔ ∃ op ∈ tk, op.isMeas = true ∧ q ∈ op.qubits := by
  unfold measMaskTk
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨op, hop, hbit⟩
    cases hm : op.isMeas
    · simp [hm] at hbit
    · exact ⟨op, hop, hm, (testBit_opMask op q).mp (by simpa [hm] using hbit)⟩
  · rintro ⟨op, hop, hm, hq⟩
    exact ⟨op, hop, by simp [hm, (testBit_opMask op q).mpr hq]⟩

private lemma testBit_touchMaskTk {n : ℕ} (tk : List (OpH n)) (q : Fin n) :
    (touchMaskTk tk).testBit q.val = true ↔ q ∈ CircuitH.touched tk := by
  unfold touchMaskTk CircuitH.touched
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_flatMap]
  simp_rw [testBit_opMask]

def preppedMaskTicks {n : ℕ} (tks : List (List (OpH n))) (acc : ℕ := 0) : ℕ :=
  tks.foldl (fun m tk => m ||| prepMaskTk tk) acc

def measuredMaskTicks {n : ℕ} (tks : List (List (OpH n))) (acc : ℕ := 0) : ℕ :=
  tks.foldl (fun m tk => m ||| measMaskTk tk) acc

private lemma testBit_preppedMaskTicks {n : ℕ} (C : CircuitH n) (k : ℕ) (q : Fin n) :
    (preppedMaskTicks (C.ticks.take k) 0).testBit q.val = true ↔ q ∈ C.preppedBefore k := by
  unfold preppedMaskTicks CircuitH.preppedBefore
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_filter,
    List.mem_flatten]
  constructor
  · rintro ⟨tk, htk, hbit⟩
    obtain ⟨op, hop, hp, hq⟩ := (testBit_prepMaskTk tk q).mp hbit
    exact ⟨op, ⟨⟨tk, htk, hop⟩, hp⟩, hq⟩
  · rintro ⟨op, ⟨⟨tk, htk, hop⟩, hp⟩, hq⟩
    exact ⟨tk, htk, (testBit_prepMaskTk tk q).mpr ⟨op, hop, hp, hq⟩⟩

private lemma testBit_measuredMaskTicks {n : ℕ} (C : CircuitH n) (k : ℕ) (q : Fin n) :
    (measuredMaskTicks (C.ticks.take k) 0).testBit q.val = true ↔ q ∈ C.measuredBefore k := by
  unfold measuredMaskTicks CircuitH.measuredBefore
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_flatMap, List.mem_filter,
    List.mem_flatten]
  constructor
  · rintro ⟨tk, htk, hbit⟩
    obtain ⟨op, hop, hm, hq⟩ := (testBit_measMaskTk tk q).mp hbit
    exact ⟨op, ⟨⟨tk, htk, hop⟩, hm⟩, hq⟩
  · rintro ⟨op, ⟨⟨tk, htk, hop⟩, hm⟩, hq⟩
    exact ⟨tk, htk, (testBit_measMaskTk tk q).mpr ⟨op, hop, hm, hq⟩⟩

private lemma list_take_succ_of_drop_cons {α : Type*} (l : List α) (k : ℕ) (x : α) (xs : List α)
    (h : l.drop k = x :: xs) :
    l.take (k + 1) = l.take k ++ [x] ∧ l.drop (k + 1) = xs := by
  have hk : k < l.length := by
    by_contra hle
    have h1 : l.drop k = [] := List.drop_of_length_le (Nat.not_lt.mp hle)
    rw [h1] at h
    cases h
  have hcons : l.drop k = l[k] :: l.drop (k + 1) := (List.cons_getElem_drop_succ (h := hk)).symm
  rw [h] at hcons
  injection hcons with hget hdrop
  refine ⟨?_, hdrop.symm⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, ← hget]
  rfl

/-- Fast single-pass location list construction identical to `CircuitH.locs`. -/
def fastIdles (n prepped meas tmask : ℕ) : List (OpH n) :=
  ((List.finRange n).filter fun q =>
    prepped.testBit q.val && !(meas.testBit q.val) && !(tmask.testBit q.val)).map OpH.idle

def fastLocsAux (n prepped meas : ℕ) : List (List (OpH n)) → List (OpH n)
  | [] => []
  | tk :: rest =>
      tk ++ fastIdles n prepped meas (touchMaskTk tk) ++
        fastLocsAux n (prepped ||| prepMaskTk tk) (meas ||| measMaskTk tk) rest

def fastLocs (n : ℕ) (ticks : List (List (OpH n))) : List (OpH n) :=
  fastLocsAux n 0 0 ticks

private lemma fastLocsAux_eq {n : ℕ} (C : CircuitH n) (rev : List (List (OpH n))) (k : ℕ)
    (hdrop : C.ticks.drop k = rev) :
    fastLocsAux n (preppedMaskTicks (C.ticks.take k) 0) (measuredMaskTicks (C.ticks.take k) 0) rev =
      ((rev.zipIdx k).map fun p => p.1 ++ C.idles p.2 p.1).flatten := by
  induction rev generalizing k with
  | nil => simp [fastLocsAux]
  | cons tk rest ih =>
    obtain ⟨htake, hdrop'⟩ := list_take_succ_of_drop_cons C.ticks k tk rest hdrop
    simp only [fastLocsAux, List.zipIdx_cons, List.map_cons, List.flatten_cons]
    have hid : fastIdles n (preppedMaskTicks (C.ticks.take k) 0)
        (measuredMaskTicks (C.ticks.take k) 0) (touchMaskTk tk) = C.idles k tk := by
      unfold fastIdles CircuitH.idles
      congr 1
      refine List.filter_congr fun q _ => ?_
      have hp : (preppedMaskTicks (C.ticks.take k) 0).testBit q.val = decide (q ∈ C.preppedBefore k) := by
        rw [Bool.eq_iff_iff, testBit_preppedMaskTicks, decide_eq_true_eq]
      have hm : (measuredMaskTicks (C.ticks.take k) 0).testBit q.val = decide (q ∈ C.measuredBefore k) := by
        rw [Bool.eq_iff_iff, testBit_measuredMaskTicks, decide_eq_true_eq]
      have ht : (touchMaskTk tk).testBit q.val = decide (q ∈ CircuitH.touched tk) := by
        rw [Bool.eq_iff_iff, testBit_touchMaskTk, decide_eq_true_eq]
      simp [hp, hm, ht, Bool.and_assoc]
    have hp' : preppedMaskTicks (C.ticks.take k) 0 ||| prepMaskTk tk =
        preppedMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [preppedMaskTicks]
    have hm' : measuredMaskTicks (C.ticks.take k) 0 ||| measMaskTk tk =
        measuredMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [measuredMaskTicks]
    rw [hid, hp', hm', ih (k + 1) hdrop', List.append_assoc]

/-- Exact equality between single-pass `fastLocs` and `CircuitH.locs`. -/
lemma fastLocs_eq_locs {n : ℕ} (C : CircuitH n) : fastLocs n C.ticks = C.locs := by
  have h := fastLocsAux_eq C C.ticks 0 rfl
  simpa [fastLocs, CircuitH.locs, preppedMaskTicks, measuredMaskTicks] using h

/-- Fast single-pass peak live-qubit counter equal to `CircuitH.peakLiveQubits`. -/
def liveCountBit (n prepped meas : ℕ) : ℕ :=
  (List.finRange n).countP fun q => prepped.testBit q.val && !(meas.testBit q.val)

def fastPeakLiveAux (n prepped meas curMax : ℕ) : List (List (OpH n)) → ℕ
  | [] => max curMax (liveCountBit n prepped meas)
  | tk :: rest =>
      let m' := max curMax (liveCountBit n prepped meas)
      fastPeakLiveAux n (prepped ||| prepMaskTk tk) (meas ||| measMaskTk tk) m' rest

def fastPeakLive (n : ℕ) (ticks : List (List (OpH n))) : ℕ :=
  fastPeakLiveAux n 0 0 0 ticks

private lemma countP_finRange_eq_card_filter {n : ℕ} (b : Fin n → Bool) :
    (List.finRange n).countP b = (Finset.univ.filter fun q => b q = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange n).filter b).Nodup := (List.nodup_finRange n).filter b
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext q
  simp

private lemma liveCountBit_eq {n : ℕ} (C : CircuitH n) (k : ℕ) :
    liveCountBit n (preppedMaskTicks (C.ticks.take k) 0) (measuredMaskTicks (C.ticks.take k) 0) =
      (C.liveQubitsAt k).card := by
  unfold liveCountBit CircuitH.liveQubitsAt
  rw [countP_finRange_eq_card_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
  rw [testBit_preppedMaskTicks]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun hmem => by
      have htb := (testBit_measuredMaskTicks C k q).mpr hmem
      rw [hm] at htb
      cases htb⟩
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    cases htb : (measuredMaskTicks (C.ticks.take k) 0).testBit q.val
    · rfl
    · exact absurd ((testBit_measuredMaskTicks C k q).mp htb) hm

private lemma list_range_foldl_max_shift (m c0 : ℕ) (f : ℕ → ℕ) (s : ℕ) :
    (List.range (m + 1)).foldl (fun acc i => max acc (f (s + i))) c0 =
      (List.range m).foldl (fun acc i => max acc (f (s + 1 + i))) (max c0 (f s)) := by
  induction m generalizing c0 s with
  | zero => simp [List.range_one]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih c0 s]
    simp [List.range_succ, List.foldl_append, Nat.add_assoc, Nat.add_comm 1 m]

private lemma fastPeakLiveAux_eq {n : ℕ} (C : CircuitH n) (rev : List (List (OpH n)))
    (k curMax : ℕ) (hdrop : C.ticks.drop k = rev) (hk : k ≤ C.ticks.length) :
    fastPeakLiveAux n (preppedMaskTicks (C.ticks.take k) 0)
        (measuredMaskTicks (C.ticks.take k) 0) curMax rev =
      (List.range (rev.length + 1)).foldl
        (fun acc i => max acc (C.liveQubitsAt (k + i)).card) curMax := by
  induction rev generalizing k curMax with
  | nil =>
    simp [fastPeakLiveAux, liveCountBit_eq]
  | cons tk rest ih =>
    obtain ⟨htake, hdrop'⟩ := list_take_succ_of_drop_cons C.ticks k tk rest hdrop
    have hk' : k + 1 ≤ C.ticks.length := by
      have : (C.ticks.drop k).length = rest.length + 1 := by rw [hdrop]; rfl
      simp only [List.length_drop] at this
      omega
    have hp' : preppedMaskTicks (C.ticks.take k) 0 ||| prepMaskTk tk =
        preppedMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [preppedMaskTicks]
    have hm' : measuredMaskTicks (C.ticks.take k) 0 ||| measMaskTk tk =
        measuredMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [measuredMaskTicks]
    simp only [fastPeakLiveAux, List.length_cons]
    rw [liveCountBit_eq, hp', hm', ih (k + 1) _ hdrop' hk']
    exact (list_range_foldl_max_shift (rest.length + 1) curMax
      (fun i => (C.liveQubitsAt i).card) k).symm

/-- Exact equality between single-pass `fastPeakLive` and `CircuitH.peakLiveQubits`. -/
lemma fastPeakLive_eq {n : ℕ} (C : CircuitH n) : fastPeakLive n C.ticks = C.peakLiveQubits := by
  have h := fastPeakLiveAux_eq C C.ticks 0 0 rfl (Nat.zero_le _)
  simpa [fastPeakLive, CircuitH.peakLiveQubits, preppedMaskTicks, measuredMaskTicks] using h

/-- Pure bitmask duplicate-free qubit list check. -/
def nodupQubitsAux {n : ℕ} (seen : ℕ) : List (Fin n) → Bool
  | [] => true
  | q :: qs => !(seen.testBit q.val) && nodupQubitsAux (seen ||| 2 ^ q.val) qs

private lemma nodupQubitsAux_sound {n : ℕ} (seen : ℕ) (qs : List (Fin n))
    (h : nodupQubitsAux seen qs = true) :
    (∀ q ∈ qs, seen.testBit q.val = false) ∧ qs.Nodup := by
  induction qs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [nodupQubitsAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hmem, hnodup⟩ := ih (seen ||| 2 ^ x.val) h.2
    refine ⟨fun q hq => ?_, List.nodup_cons.mpr ⟨fun hxin => ?_, hnodup⟩⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact h.1
      · have h0 := hmem q hq'
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h0
        exact h0.1
    · have h0 := hmem x hxin
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at h0

/-- Per-operation preparation/measurement precondition check at tick bitmasks `(prepped, meas)`. -/
def opPrecondOK {n : ℕ} (prepped meas : ℕ) (op : OpH n) : Bool :=
  op.qubits.all fun q =>
    (if op.isPrep then !(prepped.testBit q.val) else prepped.testBit q.val) &&
    !(meas.testBit q.val)

/-- Single-pass pure-`Bool`/`Nat` circuit validity checker (`fastValid_sound` implies `CircuitH.Valid`). -/
def fastValidAux (n prepped meas : ℕ) : List (List (OpH n)) → Bool
  | [] => (List.finRange n).all fun q => prepped.testBit q.val && meas.testBit q.val
  | tk :: rest =>
      nodupQubitsAux 0 (CircuitH.touched tk) &&
      tk.all (opPrecondOK prepped meas) &&
      fastValidAux n (prepped ||| prepMaskTk tk) (meas ||| measMaskTk tk) rest

def fastValid (n : ℕ) (ticks : List (List (OpH n))) : Bool :=
  fastValidAux n 0 0 ticks

private lemma filter_flatMap_sublist {α β : Type*} (l : List α) (p : α → Bool) (f : α → List β) :
    ((l.filter p).flatMap f).Sublist (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases p x
    · exact ih.trans (List.sublist_append_right _ _)
    · exact List.Sublist.append (List.Sublist.refl _) ih

private lemma fastValidAux_props {n prepped meas : ℕ} (rest : List (List (OpH n)))
    (h : fastValidAux n prepped meas rest = true) :
    (∀ tk ∈ rest, (CircuitH.touched tk).Nodup) ∧
    (∀ q ∈ ((rest.flatten.filter OpH.isPrep).flatMap OpH.qubits), prepped.testBit q.val = false) ∧
    ((rest.flatten.filter OpH.isPrep).flatMap OpH.qubits).Nodup ∧
    (∀ q ∈ ((rest.flatten.filter OpH.isMeas).flatMap OpH.qubits), meas.testBit q.val = false) ∧
    ((rest.flatten.filter OpH.isMeas).flatMap OpH.qubits).Nodup ∧
    (∀ q : Fin n, (preppedMaskTicks rest prepped).testBit q.val = true ∧
      (measuredMaskTicks rest meas).testBit q.val = true) := by
  induction rest generalizing prepped meas with
  | nil =>
    simp only [fastValidAux, List.all_eq_true, Bool.and_eq_true] at h
    refine ⟨by simp, by simp, List.nodup_nil, by simp, List.nodup_nil, fun q => h q (List.mem_finRange q)⟩
  | cons tk rest ih =>
    simp only [fastValidAux, Bool.and_eq_true] at h
    obtain ⟨⟨hnodup_tk, hprecond_tk⟩, hrec⟩ := h
    have htouch_nd : (CircuitH.touched tk).Nodup := (nodupQubitsAux_sound 0 _ hnodup_tk).2
    rw [List.all_eq_true] at hprecond_tk
    obtain ⟨ih_touch, ih_p_fresh, ih_p_nd, ih_m_fresh, ih_m_nd, ih_cov⟩ := ih hrec
    have htk_p_nd : ((tk.filter OpH.isPrep).flatMap OpH.qubits).Nodup :=
      (filter_flatMap_sublist tk OpH.isPrep OpH.qubits).nodup htouch_nd
    have htk_m_nd : ((tk.filter OpH.isMeas).flatMap OpH.qubits).Nodup :=
      (filter_flatMap_sublist tk OpH.isMeas OpH.qubits).nodup htouch_nd
    have htk_p_fresh : ∀ q ∈ ((tk.filter OpH.isPrep).flatMap OpH.qubits),
        prepped.testBit q.val = false := by
      intro q hq
      simp only [List.mem_flatMap, List.mem_filter] at hq
      obtain ⟨op, ⟨hop, hp⟩, hqop⟩ := hq
      have hopc := hprecond_tk op hop
      unfold opPrecondOK at hopc
      rw [List.all_eq_true] at hopc
      have hqb := hopc q hqop
      simp only [hp, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hqb
      exact hqb.1
    have htk_m_fresh : ∀ q ∈ ((tk.filter OpH.isMeas).flatMap OpH.qubits),
        meas.testBit q.val = false := by
      intro q hq
      simp only [List.mem_flatMap, List.mem_filter] at hq
      obtain ⟨op, ⟨hop, _⟩, hqop⟩ := hq
      have hopc := hprecond_tk op hop
      unfold opPrecondOK at hopc
      rw [List.all_eq_true] at hopc
      have hqb := hopc q hqop
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hqb
      exact hqb.2
    have hp_disj : ∀ a ∈ ((tk.filter OpH.isPrep).flatMap OpH.qubits),
        ∀ b ∈ ((rest.flatten.filter OpH.isPrep).flatMap OpH.qubits), a ≠ b := by
      rintro q hq1 _ hq2 rfl
      have hbit := ih_p_fresh q hq2
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hbit
      simp only [List.mem_flatMap, List.mem_filter] at hq1
      obtain ⟨op, ⟨hop, hp⟩, hqop⟩ := hq1
      have hpm : (prepMaskTk tk).testBit q.val = true :=
        (testBit_prepMaskTk tk q).mpr ⟨op, hop, hp, hqop⟩
      rw [hpm] at hbit
      cases hbit.2
    have hm_disj : ∀ a ∈ ((tk.filter OpH.isMeas).flatMap OpH.qubits),
        ∀ b ∈ ((rest.flatten.filter OpH.isMeas).flatMap OpH.qubits), a ≠ b := by
      rintro q hq1 _ hq2 rfl
      have hbit := ih_m_fresh q hq2
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hbit
      simp only [List.mem_flatMap, List.mem_filter] at hq1
      obtain ⟨op, ⟨hop, hm⟩, hqop⟩ := hq1
      have hmm : (measMaskTk tk).testBit q.val = true :=
        (testBit_measMaskTk tk q).mpr ⟨op, hop, hm, hqop⟩
      rw [hmm] at hbit
      cases hbit.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact htouch_nd
      · exact ih_touch x hx'
    · intro q hq
      simp only [List.flatten_cons, List.filter_append, List.flatMap_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact htk_p_fresh q hq
      · exact ((Bool.or_eq_false_iff.mp (by simpa [Nat.testBit_or] using ih_p_fresh q hq))).1
    · simp only [List.flatten_cons, List.filter_append, List.flatMap_append]
      exact (List.nodup_append).2 ⟨htk_p_nd, ih_p_nd, hp_disj⟩
    · intro q hq
      simp only [List.flatten_cons, List.filter_append, List.flatMap_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact htk_m_fresh q hq
      · exact ((Bool.or_eq_false_iff.mp (by simpa [Nat.testBit_or] using ih_m_fresh q hq))).1
    · simp only [List.flatten_cons, List.filter_append, List.flatMap_append]
      exact (List.nodup_append).2 ⟨htk_m_nd, ih_m_nd, hm_disj⟩
    · intro q
      simpa [preppedMaskTicks, measuredMaskTicks] using ih_cov q

private lemma fastValidAux_at_tk {n : ℕ} (C : CircuitH n) (rev : List (List (OpH n)))
    (k : ℕ) (hdrop : C.ticks.drop k = rev)
    (h : fastValidAux n (preppedMaskTicks (C.ticks.take k) 0)
      (measuredMaskTicks (C.ticks.take k) 0) rev = true) :
    ∀ p ∈ rev.zipIdx k, ∀ op ∈ p.1, ∀ q ∈ op.qubits,
      (op.isPrep = false → q ∈ C.preppedBefore p.2) ∧ q ∉ C.measuredBefore p.2 := by
  induction rev generalizing k with
  | nil => simp
  | cons tk rest ih =>
    obtain ⟨htake, hdrop'⟩ := list_take_succ_of_drop_cons C.ticks k tk rest hdrop
    simp only [fastValidAux, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨_, hpre⟩, hrec⟩ := h
    have hp' : preppedMaskTicks (C.ticks.take k) 0 ||| prepMaskTk tk =
        preppedMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [preppedMaskTicks]
    have hm' : measuredMaskTicks (C.ticks.take k) 0 ||| measMaskTk tk =
        measuredMaskTicks (C.ticks.take (k + 1)) 0 := by
      rw [htake]; simp [measuredMaskTicks]
    rw [hp', hm'] at hrec
    intro p hp op hop q hq
    simp only [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have hopc := hpre op hop
      unfold opPrecondOK at hopc
      rw [List.all_eq_true] at hopc
      have hqb := hopc q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hqb
      refine ⟨fun hnot => ?_, fun hmem => ?_⟩
      · rw [← testBit_preppedMaskTicks C k q]
        simpa [hnot] using hqb.1
      · have htb := (testBit_measuredMaskTicks C k q).mpr hmem
        rw [hqb.2] at htb
        cases htb
    · exact ih (k + 1) hdrop' hrec p hp' op hop q hq

/-- Soundness of single-pass `fastValid` for `CircuitH.Valid`. -/
theorem fastValid_sound {n : ℕ} (C : CircuitH n) (h : fastValid n C.ticks = true) : C.Valid := by
  unfold fastValid at h
  obtain ⟨htouch, _, hprep_nd, _, hmeas_nd, hcov⟩ := fastValidAux_props C.ticks h
  have hprep_all : ∀ q : Fin n, q ∈ ((C.ticks.flatten.filter OpH.isPrep).flatMap OpH.qubits) := by
    intro q
    have hmem := (testBit_preppedMaskTicks C C.ticks.length q).mp (by
      rw [List.take_length]; exact (hcov q).1)
    simpa [CircuitH.preppedBefore, List.take_length] using hmem
  have hmeas_all : ∀ q : Fin n, q ∈ ((C.ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits) := by
    intro q
    have hmem := (testBit_measuredMaskTicks C C.ticks.length q).mp (by
      rw [List.take_length]; exact (hcov q).2)
    simpa [CircuitH.measuredBefore, List.take_length] using hmem
  have hprep_perm : ((C.ticks.flatten.filter OpH.isPrep).flatMap OpH.qubits).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hprep_nd (List.nodup_finRange n)).mpr
      fun q => ⟨fun _ => List.mem_finRange q, fun _ => hprep_all q⟩
  have hmeas_perm : ((C.ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hmeas_nd (List.nodup_finRange n)).mpr
      fun q => ⟨fun _ => List.mem_finRange q, fun _ => hmeas_all q⟩
  have hprecond := fastValidAux_at_tk C C.ticks 0 rfl (by simpa [preppedMaskTicks, measuredMaskTicks] using h)
  exact ⟨htouch, hprep_perm, hmeas_perm, by simpa using hprecond⟩

end FastCheckers

/-! ## Bit-Sliced $O(|L|)$ Vectorized Detector & Stabilizer-Coset Checkers -/

section VectorCheckers

/-- Vectorized state `(ax, bz, ph0, ph1)` propagating a batch of initial Paulis simultaneously. -/
abbrev VSt := List ℕ × List ℕ × ℕ × ℕ

def vecInitAB (n : ℕ) (aList bList : List ℕ) : VSt :=
  ((List.range n).map (colN aList), (List.range n).map (colN bList), 0, 0)

def vecInit (n : ℕ) (certs : List ℕ) : VSt :=
  (List.replicate n 0, (List.range n).map (colN certs), 0, 0)

def vecStep {n : ℕ} (st : VSt) (op : OpH n) : VSt :=
  let (ax, bz, ph0, ph1) := st
  match op with
  | .cx c t =>
      (ax.set t.val (gd ax t.val ^^^ gd ax c.val),
       bz.set c.val (gd bz c.val ^^^ gd bz t.val), ph0, ph1)
  | .prepX q | .hGate q | .measX q =>
      let aq := gd ax q.val
      let bq := gd bz q.val
      (ax.set q.val bq, bz.set q.val aq, ph0, ph1 ^^^ (aq &&& bq))
  | .sGate q =>
      let aq := gd ax q.val
      (ax, bz.set q.val (gd bz q.val ^^^ aq), ph0 ^^^ aq, ph1 ^^^ (ph0 &&& aq))
  | .sdgGate q =>
      let aq := gd ax q.val
      (ax, bz.set q.val (gd bz q.val ^^^ aq), ph0 ^^^ aq, ph1 ^^^ aq ^^^ (ph0 &&& aq))
  | .xGate q => (ax, bz, ph0, ph1 ^^^ gd bz q.val)
  | .zGate q => (ax, bz, ph0, ph1 ^^^ gd ax q.val)
  | _ => st

def vecIter {n : ℕ} (ops : List (OpH n)) (st : VSt) : VSt :=
  ops.foldl vecStep st

def rowFromColsAux (cols : List ℕ) (idx : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let prev := rowFromColsAux cols idx k
      if (gd cols k).testBit idx then prev ||| 2 ^ k else prev

private lemma testBit_rowFromColsAux (cols : List ℕ) (idx k q : ℕ) :
    (rowFromColsAux cols idx k).testBit q = (decide (q < k) && (gd cols q).testBit idx) := by
  induction k generalizing q with
  | zero => simp [rowFromColsAux]
  | succ k ih =>
    simp only [rowFromColsAux]
    split_ifs with hk
    · rw [Nat.testBit_or, ih q, Nat.testBit_two_pow]
      by_cases hqk : q = k
      · subst hqk; simp [hk]
      · have hlt : (q < k + 1) ↔ (q < k) := by omega
        simp [hlt]
        exact fun h => absurd h.symm hqk
    · rw [ih q]
      by_cases hqk : q = k
      · subst hqk; simp [hk]
      · have hlt : (q < k + 1) ↔ (q < k) := by omega
        simp [hlt]

private lemma rowFromColsAux_lt (cols : List ℕ) (idx k : ℕ) :
    rowFromColsAux cols idx k < 2 ^ k := by
  induction k with
  | zero => simp [rowFromColsAux]
  | succ k ih =>
    simp only [rowFromColsAux]
    have hp : rowFromColsAux cols idx k < 2 ^ (k + 1) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
    split_ifs
    · exact Nat.or_lt_two_pow hp (Nat.pow_lt_pow_right (by omega) (by omega))
    · exact hp

lemma colN_testBit (l : List ℕ) (q i : ℕ) (hi : i < l.length) :
    (colN l q).testBit i = l[i].testBit q := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [colN, List.foldr_cons]
    cases i with
    | succ i' =>
      simp only [List.getElem_cons_succ, Nat.testBit_bit_succ]
      exact ih i' (by simp at hi; omega)
    | zero => simp

def phAt (ph0 ph1 i : ℕ) : Fin 4 :=
  ⟨(if ph0.testBit i then 1 else 0) + 2 * (if ph1.testBit i then 1 else 0), by
    cases ph0.testBit i <;> cases ph1.testBit i <;> decide⟩

def VecInv (n i : ℕ) (vst : VSt) (st : ℕ × ℕ × Fin 4) : Prop :=
  vst.1.length = n ∧ vst.2.1.length = n ∧
  (∀ q : Fin n, (gd vst.1 q.val).testBit i = st.1.testBit q.val) ∧
  (∀ q : Fin n, (gd vst.2.1 q.val).testBit i = st.2.1.testBit q.val) ∧
  phAt vst.2.2.1 vst.2.2.2 i = st.2.2

private lemma testBit_setB (a q : ℕ) (v : Bool) (r : ℕ) :
    (setB a q v).testBit r = if q = r then v else a.testBit r := by
  unfold setB
  split_ifs with h1 h2 h2
  · subst h2; exact h1
  · rfl
  · subst h2
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    cases hv : v <;> cases ha : a.testBit q <;> simp_all
  · rw [Nat.testBit_xor, Nat.testBit_two_pow]
    simp [h2]

private lemma vecStep_preserves {n i : ℕ} (vst : VSt) (st : ℕ × ℕ × Fin 4) (op : OpH n)
    (h : VecInv n i vst st) : VecInv n i (vecStep vst op) (stepNH st op) := by
  rcases vst with ⟨ax, bz, ph0, ph1⟩
  rcases st with ⟨a, b, ph⟩
  rcases h with ⟨haxL, hbzL, haxB, hbzB, hph⟩
  dsimp only at haxL hbzL haxB hbzB hph
  cases op with
  | cx c t =>
    refine ⟨by simp [vecStep, haxL], by simp [vecStep, hbzL], fun q => ?_, fun q => ?_, ?_⟩
    · simp only [vecStep, stepNH, OpH.fxN]
      rw [gd_set _ _ _ _ (by rw [haxL]; exact t.isLt)]
      by_cases hqt : t.val = q.val
      · have hqt' : q = t := Fin.ext hqt.symm
        rw [if_pos hqt, Nat.testBit_xor, haxB t, haxB c]
        cases hc : a.testBit c.val
        · simp [hqt']
        · simp [hqt', Nat.testBit_xor, Nat.testBit_two_pow_self]
      · rw [if_neg hqt, haxB q]
        cases hc : a.testBit c.val
        · rfl
        · simp [Nat.testBit_xor, hqt]
    · simp only [vecStep, stepNH, OpH.fzN]
      rw [gd_set _ _ _ _ (by rw [hbzL]; exact c.isLt)]
      by_cases hqc : c.val = q.val
      · have hqc' : q = c := Fin.ext hqc.symm
        rw [if_pos hqc, Nat.testBit_xor, hbzB c, hbzB t]
        cases ht : b.testBit t.val
        · simp [hqc']
        · simp [hqc', Nat.testBit_xor, Nat.testBit_two_pow_self]
      · rw [if_neg hqc, hbzB q]
        cases ht : b.testBit t.val
        · rfl
        · simp [Nat.testBit_xor, hqc]
    · simpa [vecStep, stepNH, OpH.sg4N] using hph
  | prepX r | hGate r | measX r =>
    refine ⟨by simp [vecStep, haxL], by simp [vecStep, hbzL], fun q => ?_, fun q => ?_, ?_⟩
    · simp only [vecStep, stepNH, OpH.fxN]
      rw [gd_set _ _ _ _ (by rw [haxL]; exact r.isLt), testBit_setB]
      by_cases hqr : r.val = q.val
      · simp [hqr, hbzB q]
      · simp [hqr, haxB q]
    · simp only [vecStep, stepNH, OpH.fzN]
      rw [gd_set _ _ _ _ (by rw [hbzL]; exact r.isLt), testBit_setB]
      by_cases hqr : r.val = q.val
      · simp [hqr, haxB q]
      · simp [hqr, hbzB q]
    · apply Fin.ext
      simp only [vecStep, stepNH, OpH.sg4N, phAt, Fin.val_mk,
        Nat.testBit_xor, Nat.testBit_and, haxB r, hbzB r] at hph ⊢
      rw [← hph]
      rcases Bool.eq_false_or_eq_true (ph0.testBit i) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (ph1.testBit i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (a.testBit r.val) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (b.testBit r.val) with hb | hb <;>
        simp [h0, h1, ha, hb]
  | sGate r =>
    refine ⟨by simp [vecStep, haxL], by simp [vecStep, hbzL], fun q => haxB q, fun q => ?_, ?_⟩
    · simp only [vecStep, stepNH, OpH.fzN]
      rw [gd_set _ _ _ _ (by rw [hbzL]; exact r.isLt)]
      by_cases hqr : r.val = q.val
      · have hqr' : q = r := Fin.ext hqr.symm
        rw [if_pos hqr, Nat.testBit_xor, hbzB r, haxB r]
        cases ha : a.testBit r.val <;> simp [hqr', Nat.testBit_xor, Nat.testBit_two_pow_self]
      · rw [if_neg hqr, hbzB q]
        cases ha : a.testBit r.val <;> simp [Nat.testBit_xor, hqr]
    · apply Fin.ext
      simp only [vecStep, stepNH, OpH.sg4N, phAt, Fin.val_mk,
        Nat.testBit_xor, Nat.testBit_and, haxB r] at hph ⊢
      rw [← hph]
      rcases Bool.eq_false_or_eq_true (ph0.testBit i) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (ph1.testBit i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (a.testBit r.val) with ha | ha <;>
        simp [h0, h1, ha]
  | sdgGate r =>
    refine ⟨by simp [vecStep, haxL], by simp [vecStep, hbzL], fun q => haxB q, fun q => ?_, ?_⟩
    · simp only [vecStep, stepNH, OpH.fzN]
      rw [gd_set _ _ _ _ (by rw [hbzL]; exact r.isLt)]
      by_cases hqr : r.val = q.val
      · have hqr' : q = r := Fin.ext hqr.symm
        rw [if_pos hqr, Nat.testBit_xor, hbzB r, haxB r]
        cases ha : a.testBit r.val <;> simp [hqr', Nat.testBit_xor, Nat.testBit_two_pow_self]
      · rw [if_neg hqr, hbzB q]
        cases ha : a.testBit r.val <;> simp [Nat.testBit_xor, hqr]
    · apply Fin.ext
      simp only [vecStep, stepNH, OpH.sg4N, phAt, Fin.val_mk,
        Nat.testBit_xor, Nat.testBit_and, haxB r] at hph ⊢
      rw [← hph]
      rcases Bool.eq_false_or_eq_true (ph0.testBit i) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (ph1.testBit i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (a.testBit r.val) with ha | ha <;>
        simp [h0, h1, ha]
  | xGate r =>
    refine ⟨haxL, hbzL, haxB, hbzB, ?_⟩
    apply Fin.ext
    simp only [vecStep, stepNH, OpH.sg4N, phAt, Fin.val_mk, Nat.testBit_xor, hbzB r] at hph ⊢
    rw [← hph]
    rcases Bool.eq_false_or_eq_true (ph0.testBit i) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (ph1.testBit i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (b.testBit r.val) with hb | hb <;>
      simp [h0, h1, hb]
  | zGate r =>
    refine ⟨haxL, hbzL, haxB, hbzB, ?_⟩
    apply Fin.ext
    simp only [vecStep, stepNH, OpH.sg4N, phAt, Fin.val_mk, Nat.testBit_xor, haxB r] at hph ⊢
    rw [← hph]
    rcases Bool.eq_false_or_eq_true (ph0.testBit i) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (ph1.testBit i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (a.testBit r.val) with ha | ha <;>
      simp [h0, h1, ha]
  | prepZ _ | prepT _ | idle _ | measZ _ =>
    refine ⟨haxL, hbzL, haxB, hbzB, ?_⟩
    simpa [vecStep, stepNH, OpH.sg4N] using hph

private lemma vecIter_preserves {n i : ℕ} (ops : List (OpH n)) (vst : VSt) (st : ℕ × ℕ × Fin 4)
    (h : VecInv n i vst st) : VecInv n i (vecIter ops vst) (iterNH ops st) := by
  induction ops generalizing vst st with
  | nil => exact h
  | cons op rest ih => exact ih (vecStep vst op) (stepNH st op) (vecStep_preserves vst st op h)

private lemma vecInitAB_inv {n : ℕ} (aList bList : List ℕ) (hle : aList.length = bList.length)
    (i : ℕ) (hi : i < aList.length) :
    VecInv n i (vecInitAB n aList bList) (aList[i], bList[i], 0) := by
  refine ⟨by simp [vecInitAB], by simp [vecInitAB], fun q => ?_, fun q => ?_, ?_⟩
  · simp [vecInitAB, gd, colN_testBit aList q.val i hi]
  · simp [vecInitAB, gd, colN_testBit bList q.val i (hle ▸ hi)]
  · simp [vecInitAB, phAt]

private lemma vecInit_inv {n : ℕ} (certs : List ℕ) (i : ℕ) (hi : i < certs.length) :
    VecInv n i (vecInit n certs) (0, certs[i], 0) := by
  refine ⟨by simp [vecInit], by simp [vecInit], fun q => ?_, fun q => ?_, ?_⟩
  · simp [vecInit, gd]
  · simp [vecInit, gd, colN_testBit certs q.val i hi]
  · simp [vecInit, phAt]

private lemma setB_lt_two_pow {n a q : ℕ} (ha : a < 2 ^ n) (hq : q < n) (v : Bool) :
    setB a q v < 2 ^ n := by
  unfold setB
  split_ifs
  · exact ha
  · exact Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by omega) hq)

private lemma iterNH_lt_two_pow {n : ℕ} (ops : List (OpH n)) (a b : ℕ) (ph : Fin 4)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (iterNH ops (a, b, ph)).1 < 2 ^ n ∧ (iterNH ops (a, b, ph)).2.1 < 2 ^ n := by
  induction ops generalizing a b ph with
  | nil => exact ⟨ha, hb⟩
  | cons op rest ih =>
    apply ih
    · cases op with
      | cx c t =>
        simp only [OpH.fxN]
        split_ifs
        · exact Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by omega) t.isLt)
        · exact ha
      | prepX q | hGate q | measX q => exact setB_lt_two_pow ha q.isLt _
      | _ => exact ha
    · cases op with
      | cx c t =>
        simp only [OpH.fzN]
        split_ifs
        · exact Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by omega) c.isLt)
        · exact hb
      | prepX q | hGate q | measX q => exact setB_lt_two_pow hb q.isLt _
      | sGate q | sdgGate q =>
        simp only [OpH.fzN]
        split_ifs
        · exact Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by omega) q.isLt)
        · exact hb
      | _ => exact hb

private lemma nat_eq_of_lt_two_pow_testBit {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ q : Fin n, x.testBit q.val = y.testBit q.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

/-- Single-batch vectorized `detsOK` check over `rows` and `certs` (assuming `L` has valid `prepT` order). -/
def vecDetsOKHBlock {n : ℕ} (L : List (OpH n)) (pt twoPowN : ℕ) (rows certs : List ℕ) : Bool :=
  rows.length == certs.length &&
  rows.all (fun r => Nat.blt r twoPowN) &&
  certs.all (fun c => Nat.blt c twoPowN && (c &&& pt) == 0) &&
  let vst := vecIter L (vecInit n certs)
  vst.1.all (· == 0) && vst.2.1 == (List.range n).map (colN rows) &&
    vst.2.2.1 == 0 && vst.2.2.2 == 0

/-- Chunked (`≤ 60` rows per batch) vectorized detector check loop. -/
def vecDetsOKHLoop {n : ℕ} (L : List (OpH n)) (pt twoPowN : ℕ) :
    ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | _ + 1, [], _ :: _ => false
  | _ + 1, _ :: _, [] => false
  | fuel + 1, r :: rs, c :: cs =>
      let rChunk := (r :: rs).take 60
      let cChunk := (c :: cs).take 60
      vecDetsOKHBlock L pt twoPowN rChunk cChunk &&
        vecDetsOKHLoop L pt twoPowN fuel ((r :: rs).drop 60) ((c :: cs).drop 60)

/-- $O(|L| \cdot \lceil |rows|/60 \rceil)$ bit-sliced detector verifier. -/
def vecDetsOKH {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ) : Bool :=
  fastPrepTOrder L 0 &&
  rows.length == certs.length &&
  vecDetsOKHLoop L (prepTMask L) (2 ^ n) (rows.length + 1) rows certs

private lemma vecDetsOKHBlock_sound {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ)
    (h : vecDetsOKHBlock L (prepTMask L) (2 ^ n) rows certs = true) :
    rows.length = certs.length ∧
    ∀ wb ∈ rows.zip certs,
      ((wb.2 &&& prepTMask L) == 0) &&
        let st := iterNH L (0, wb.2, 0)
        st.1 == 0 && st.2.1 == wb.1 && st.2.2 == 0 = true := by
  unfold vecDetsOKHBlock at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hrowsLt⟩, hcerts⟩, ⟨⟨⟨hv1, hv2⟩, hvph0⟩, hvph1⟩⟩
  refine ⟨hlen, fun wb hwb => ?_⟩
  rw [List.mem_iff_getElem] at hwb
  obtain ⟨i, hi, rfl⟩ := hwb
  have hir : i < rows.length := by simp at hi; exact hi.1
  have hic : i < certs.length := hlen ▸ hir
  simp only [List.getElem_zip]
  obtain ⟨hcLt, hcand⟩ := hcerts certs[i] (List.getElem_mem hic)
  have hrowLt : rows[i] < 2 ^ n := hrowsLt rows[i] (List.getElem_mem hir)
  obtain ⟨haxL, _, haxB, hbzB, hph⟩ :=
    vecIter_preserves L (vecInit n certs) (0, certs[i], 0) (vecInit_inv certs i hic)
  have hlt := iterNH_lt_two_pow L 0 certs[i] 0 (by simp) hcLt
  have hst1 : (iterNH L (0, certs[i], 0)).1 = 0 := by
    apply nat_eq_of_lt_two_pow_testBit hlt.1 (by simp)
    intro q
    rw [← haxB q]
    have hq0 : gd (vecIter L (vecInit n certs)).1 q.val = 0 := by
      have hlen' : q.val < (vecIter L (vecInit n certs)).1.length := by omega
      have hmem : (vecIter L (vecInit n certs)).1[q.val]'hlen' = 0 :=
        hv1 _ (List.getElem_mem hlen')
      simpa [gd, List.getD_eq_getElem?_getD, hlen'] using hmem
    simp [hq0]
  have hst2 : (iterNH L (0, certs[i], 0)).2.1 = rows[i] := by
    apply nat_eq_of_lt_two_pow_testBit hlt.2 hrowLt
    intro q
    rw [← hbzB q, ← colN_testBit rows q.val i hir]
    congr 2
    have hqeq := congrArg (fun l => gd l q.val) hv2
    simpa [gd, List.getD_eq_getElem?_getD] using hqeq
  have hst3 : (iterNH L (0, certs[i], 0)).2.2 = 0 := by
    rw [← hph, hvph0, hvph1]
    simp [phAt]
  simp [hcand, hst1, hst2, hst3]

private lemma vecDetsOKHLoop_sound {n : ℕ} (L : List (OpH n)) :
    ∀ (fuel : ℕ) (rows certs : List ℕ),
      rows.length = certs.length →
      vecDetsOKHLoop L (prepTMask L) (2 ^ n) fuel rows certs = true →
      ∀ wb ∈ rows.zip certs,
        (((wb.2 &&& prepTMask L) == 0) &&
          let st := iterNH L (0, wb.2, 0)
          st.1 == 0 && st.2.1 == wb.1 && st.2.2 == 0) = true := by
  intro fuel
  induction fuel with
  | zero => intro rows certs _ h; simp [vecDetsOKHLoop] at h
  | succ fuel ih =>
    intro rows certs hlen h
    cases rows with
    | nil => cases certs <;> simp at hlen ⊢
    | cons r rs =>
      cases certs with
      | nil => simp at hlen
      | cons c cs =>
        simp only [vecDetsOKHLoop, Bool.and_eq_true] at h
        have hblk := (vecDetsOKHBlock_sound L _ _ h.1).2
        have hlen_drop : ((r :: rs).drop 60).length = ((c :: cs).drop 60).length := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        have hlen_take : ((r :: rs).take 60).length = ((c :: cs).take 60).length := by
          simp only [List.length_take, List.length_cons] at hlen ⊢; omega
        have hrest := ih ((r :: rs).drop 60) ((c :: cs).drop 60) hlen_drop h.2
        intro wb hwb
        have hzip : (r :: rs).zip (c :: cs) =
            ((r :: rs).take 60).zip ((c :: cs).take 60) ++
            ((r :: rs).drop 60).zip ((c :: cs).drop 60) := by
          rw [← List.zip_append hlen_take, List.take_append_drop, List.take_append_drop]
        rw [hzip, List.mem_append] at hwb
        rcases hwb with h1 | h2
        · simpa using hblk wb h1
        · exact hrest wb h2

/-- Soundness of chunked bit-sliced `vecDetsOKH` relative to `detsOKH`. -/
theorem vecDetsOKH_sound {n : ℕ} (L : List (OpH n)) (rows certs : List ℕ)
    (h : vecDetsOKH L rows certs = true) : detsOKH L rows certs = true := by
  unfold vecDetsOKH at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hord, hlen⟩, hloop⟩
  have hall := vecDetsOKHLoop_sound L (rows.length + 1) rows certs hlen hloop
  unfold detsOKH
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨fastPrepTOrder_sound L hord, hlen⟩, fun wb hwb => ?_⟩
  have hw := hall wb hwb
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨hand, ⟨hst1, hst2⟩, hst3⟩
  refine ⟨fun op hop => ?_, ⟨hst1, hst2⟩, hst3⟩
  match op with
  | .prepT q =>
    have hpt : (prepTMask L).testBit q.val = true := by
      unfold prepTMask
      rw [testBit_foldl_or]
      right
      refine ⟨OpH.prepT q, hop, ?_⟩
      simp [OpH.isPrepT, opMask]
    have hbit : (wb.2 &&& prepTMask L).testBit q.val = false := by rw [hand, Nat.zero_testBit]
    rw [Nat.testBit_and, hpt, Bool.and_true] at hbit
    simpa using hbit
  | .prepZ _ | .prepX _ | .hGate _ | .sGate _ | .sdgGate _ | .xGate _ | .zGate _
    | .cx _ _ | .idle _ | .measZ _ | .measX _ => rfl

/-- Vectorized single-pass `checkLocCoset` using one `vecIter` over `pref` and one over `suff`. -/
def vecCheckLocCoset (n : ℕ) (ops : List (OpH n)) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (spec : LocCosetSpec) : Bool :=
  if h : spec.locIdx < ops.length then
    let twoPowN := 2 ^ n
    let pref := ops.take (spec.locIdx + 1)
    let suff := ops.drop (spec.locIdx + 1)
    let op := ops[spec.locIdx]
    let ptPref := prepTMask pref
    let ptSuff := prepTMask suff
    let boundsOK :=
      spec.members.all (fun e => Nat.blt e.2.2.2 twoPowN && (e.2.2.2 &&& ptPref) == 0) &&
      spec.reps.all (fun r => Nat.blt r.1 twoPowN && Nat.blt r.2 twoPowN &&
        (r.1 &&& ptSuff) == 0 && (r.2 &&& ptSuff) == 0)
    let covOK := (paulisOnQubits n op.qubits).all fun (a, b) =>
      spec.members.any fun e => e.1 == a && e.2.1 == b
    let vm := vecIter pref (vecInit n (spec.members.map (·.2.2.2)))
    let memOK := spec.members.zipIdx.all fun ((a, b, repIdx, _zCert), idx) =>
      if hr : repIdx < spec.reps.length then
        let rep := spec.reps[repIdx]
        rowFromColsAux vm.1 idx n == (a ^^^ rep.1) &&
        rowFromColsAux vm.2.1 idx n == (b ^^^ rep.2)
      else false
    let vr := vecIter suff (vecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))
    let synList := (List.range spec.reps.length).map fun idx =>
      detBitsN n synRows (rowFromColsAux vr.1 idx n)
    let repOK := (List.range spec.reps.length).all fun idx =>
      let res1 := rowFromColsAux vr.1 idx n
      dec (detBitsN n synRows res1) == detBitsN n outRows res1
    boundsOK && covOK && memOK && repOK && listAllDistinct synList
  else false

lemma prepTMask_and_zero_noPrepT {n : ℕ} (ops : List (OpH n)) (m : ℕ)
    (h : (m &&& prepTMask ops) = 0) : noPrepT ops m = true := by
  unfold noPrepT
  rw [List.all_eq_true]
  intro op hop
  match op with
  | .prepT q =>
    have hpt : (prepTMask ops).testBit q.val = true := by
      unfold prepTMask
      rw [testBit_foldl_or]
      right
      exact ⟨OpH.prepT q, hop, by simp [OpH.isPrepT, opMask]⟩
    have hbit : (m &&& prepTMask ops).testBit q.val = false := by rw [h, Nat.zero_testBit]
    rw [Nat.testBit_and, hpt, Bool.and_true] at hbit
    simpa using hbit
  | .prepZ _ | .prepX _ | .hGate _ | .sGate _ | .sdgGate _ | .xGate _ | .zGate _
    | .cx _ _ | .idle _ | .measZ _ | .measX _ => rfl

/-- Soundness of vectorized `vecCheckLocCoset` relative to `checkLocCoset`. -/
lemma vecCheckLocCoset_sound (n : ℕ) (ops : List (OpH n)) (synRows outRows : List ℕ)
    (dec : ℕ → ℕ) (spec : LocCosetSpec)
    (h : vecCheckLocCoset n ops synRows outRows dec spec = true) :
    checkLocCoset n ops synRows outRows dec spec = true := by
  unfold vecCheckLocCoset at h
  unfold checkLocCoset
  split_ifs at h ⊢ with hk
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hmemB, hrepB⟩, hcovOK⟩, hmemOK⟩, hrepOK⟩, hdist⟩
  rw [List.all_eq_true] at hmemB hrepB hmemOK hrepOK
  set pref := ops.take (spec.locIdx + 1)
  set suff := ops.drop (spec.locIdx + 1)
  set vm := vecIter pref (vecInit n (spec.members.map (·.2.2.2)))
  set vr := vecIter suff (vecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))
  have hmem_res : ∀ idx (hidx : idx < spec.members.length),
      let zCert := spec.members[idx].2.2.2
      rowFromColsAux vm.1 idx n = (iterNH pref (0, zCert, 0)).1 ∧
      rowFromColsAux vm.2.1 idx n = (iterNH pref (0, zCert, 0)).2.1 := by
    intro idx hidx
    obtain ⟨hzcLt, _⟩ : spec.members[idx].2.2.2 < 2 ^ n ∧
        spec.members[idx].2.2.2 &&& prepTMask pref = 0 := by
      simpa [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using
        hmemB spec.members[idx] (List.getElem_mem hidx)
    have hlt := iterNH_lt_two_pow pref 0 spec.members[idx].2.2.2 0 (by simp) hzcLt
    have hinv := vecIter_preserves pref (vecInit n (spec.members.map (·.2.2.2)))
      (0, spec.members[idx].2.2.2, 0) (by
        have hi' : idx < (spec.members.map (·.2.2.2)).length := by simp [hidx]
        simpa using vecInit_inv (n := n) (spec.members.map (·.2.2.2)) idx hi')
    obtain ⟨_, _, haxB, hbzB, _⟩ := hinv
    have haxB' : ∀ q : Fin n, (gd vm.1 q.val).testBit idx =
        (iterNH pref (0, spec.members[idx].2.2.2, 0)).1.testBit q.val := haxB
    have hbzB' : ∀ q : Fin n, (gd vm.2.1 q.val).testBit idx =
        (iterNH pref (0, spec.members[idx].2.2.2, 0)).2.1.testBit q.val := hbzB
    refine ⟨?_, ?_⟩
    · apply nat_eq_of_lt_two_pow_testBit (rowFromColsAux_lt _ _ _) hlt.1
      intro q
      rw [testBit_rowFromColsAux]
      simp [q.isLt, haxB' q]
    · apply nat_eq_of_lt_two_pow_testBit (rowFromColsAux_lt _ _ _) hlt.2
      intro q
      rw [testBit_rowFromColsAux]
      simp [q.isLt, hbzB' q]
  have hrep_res : ∀ idx (hidx : idx < spec.reps.length),
      rowFromColsAux vr.1 idx n = (iterNH suff (spec.reps[idx].1, spec.reps[idx].2, 0)).1 := by
    intro idx hidx
    obtain ⟨⟨⟨hr1Lt, hr2Lt⟩, _⟩, _⟩ :
        ((spec.reps[idx].1 < 2 ^ n ∧ spec.reps[idx].2 < 2 ^ n) ∧
          spec.reps[idx].1 &&& prepTMask suff = 0) ∧
          spec.reps[idx].2 &&& prepTMask suff = 0 := by
      simpa [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using
        hrepB spec.reps[idx] (List.getElem_mem hidx)
    have hlt := iterNH_lt_two_pow suff spec.reps[idx].1 spec.reps[idx].2 0 hr1Lt hr2Lt
    have hinv := vecIter_preserves suff
      (vecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))
      (spec.reps[idx].1, spec.reps[idx].2, 0) (by
        have hi1 : idx < (spec.reps.map Prod.fst).length := by simp [hidx]
        simpa using vecInitAB_inv (n := n) (spec.reps.map Prod.fst) (spec.reps.map Prod.snd)
          (by simp) idx hi1)
    obtain ⟨_, _, haxB, _, _⟩ := hinv
    have haxB' : ∀ q : Fin n, (gd vr.1 q.val).testBit idx =
        (iterNH suff (spec.reps[idx].1, spec.reps[idx].2, 0)).1.testBit q.val := haxB
    apply nat_eq_of_lt_two_pow_testBit (rowFromColsAux_lt _ _ _) hlt.1
    intro q
    rw [testBit_rowFromColsAux]
    simp [q.isLt, haxB' q]
  have hmem_orig : spec.members.all (fun (a, b, repIdx, zCert) =>
      if hr : repIdx < spec.reps.length then
        let rep := spec.reps[repIdx]
        let res := iterNH pref (0, zCert, 0)
        noPrepT pref zCert && res.1 == (a ^^^ rep.1) && res.2.1 == (b ^^^ rep.2)
      else false) = true := by
    rw [List.all_eq_true]
    intro e he
    rw [List.mem_iff_getElem] at he
    obtain ⟨idx, hidx, rfl⟩ := he
    have hzi : (spec.members[idx], idx) ∈ spec.members.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp [hidx], by simp⟩
    have hm1 := hmemOK _ hzi
    obtain ⟨_, hzcPT⟩ : spec.members[idx].2.2.2 < 2 ^ n ∧
        spec.members[idx].2.2.2 &&& prepTMask pref = 0 := by
      simpa [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using
        hmemB spec.members[idx] (List.getElem_mem hidx)
    have hnoPT := prepTMask_and_zero_noPrepT pref _ hzcPT
    obtain ⟨hmr1, hmr2⟩ := hmem_res idx hidx
    dsimp only at hm1 ⊢
    simp only [List.get_eq_getElem] at hm1 ⊢
    split_ifs at hm1 ⊢ with hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hm1 ⊢
    refine ⟨⟨hnoPT, hmr1.symm.trans hm1.1⟩, hmr2.symm.trans hm1.2⟩
  have hrep_orig : spec.reps.all (fun (a', b') =>
      let res := iterNH suff (a', b', 0)
      noPrepT suff a' && noPrepT suff b' &&
        dec (detBitsN n synRows res.1) == detBitsN n outRows res.1) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨idx, hidx, rfl⟩ := hr
    obtain ⟨⟨⟨_, _⟩, hr1PT⟩, hr2PT⟩ :
        ((spec.reps[idx].1 < 2 ^ n ∧ spec.reps[idx].2 < 2 ^ n) ∧
          spec.reps[idx].1 &&& prepTMask suff = 0) ∧
          spec.reps[idx].2 &&& prepTMask suff = 0 := by
      simpa [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using
        hrepB spec.reps[idx] (List.getElem_mem hidx)
    have hno1 := prepTMask_and_zero_noPrepT suff _ hr1PT
    have hno2 := prepTMask_and_zero_noPrepT suff _ hr2PT
    have hro := hrepOK idx (List.mem_range.mpr hidx)
    rw [hrep_res idx hidx] at hro
    simp only [Bool.and_eq_true]
    exact ⟨⟨hno1, hno2⟩, hro⟩
  have hsyn_eq : (List.range spec.reps.length).map (fun idx =>
        detBitsN n synRows (rowFromColsAux vr.1 idx n)) =
      spec.reps.map (fun (a', b') => detBitsN n synRows (iterNH suff (a', b', 0)).1) := by
    apply List.ext_getElem
    · simp
    · intro idx hi1 hi2
      have hidx : idx < spec.reps.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [hrep_res idx hidx]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hcovOK, hmem_orig⟩, hrep_orig⟩, ?_⟩
  rw [← hsyn_eq]
  exact hdist

/-- Vectorized batch soundness for a list of `LocCosetSpec`s. -/
theorem vecCheckLocCosets_sound (n : ℕ) (ops : List (OpH n)) (synRows outRows : List ℕ)
    (dec : ℕ → ℕ) (specs : List LocCosetSpec)
    (h : specs.all (vecCheckLocCoset n ops synRows outRows dec) = true) :
    specs.all (checkLocCoset n ops synRows outRows dec) = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun s hs => vecCheckLocCoset_sound n ops synRows outRows dec s (h s hs)

end VectorCheckers

/-! ## Packed `List ℕ` + Depth-8 `BTree` Checkers ($n \le 256$, Zero `Fin n` Kernel Overhead) -/

section PackedCheckers

/-- Pack `OpH n` into a single `ℕ` (`tag = code % 16`, `q1 = (code / 16) % 4096`, `q2 = code / 65536`). -/
def packOp {n : ℕ} : OpH n → ℕ
  | .prepZ q   => 0  + 16 * q.val
  | .prepX q   => 1  + 16 * q.val
  | .prepT q   => 2  + 16 * q.val
  | .hGate q   => 3  + 16 * q.val
  | .sGate q   => 4  + 16 * q.val
  | .sdgGate q => 5  + 16 * q.val
  | .xGate q   => 6  + 16 * q.val
  | .zGate q   => 7  + 16 * q.val
  | .cx c t    => 8  + 16 * c.val + 65536 * t.val
  | .idle q    => 9  + 16 * q.val
  | .measZ q   => 10 + 16 * q.val
  | .measX q   => 11 + 16 * q.val

/-- Packed single-pass location list matching `C.locs.map packOp`. -/
def fastPackedLocs (n : ℕ) (ticks : List (List (OpH n))) : List ℕ :=
  (fastLocs n ticks).map packOp

lemma fastPackedLocs_eq {n : ℕ} (C : CircuitH n) :
    fastPackedLocs n C.ticks = C.locs.map packOp :=
  congrArg (List.map packOp) (fastLocs_eq_locs C)

/-- Strict kernel evaluation combinators (`simp` erases them cleanly in proofs). -/
def strictNat {α : Type*} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp] lemma strictNat_eq {α : Type*} (x : ℕ) (f : ℕ → α) : strictNat x f = f x := by
  cases x <;> rfl

/-- Depth-8 binary tree array for $O(\log n)$ functional updates/lookups (`q < 256`). -/
inductive BTree where
  | z : BTree
  | nd : ℕ → BTree → BTree → BTree
  deriving Repr, DecidableEq

def strictBTree {α : Type*} (t : BTree) (f : BTree → α) : α :=
  match t with
  | .z => f .z
  | .nd v l r => f (.nd v l r)

@[simp] lemma strictBTree_eq {α : Type*} (t : BTree) (f : BTree → α) : strictBTree t f = f t := by
  cases t <;> rfl

def bget : BTree → ℕ → ℕ → ℕ
  | .z, _, _ => 0
  | .nd v _ _, 0, _ => v
  | .nd _ l r, d + 1, i => if i % 2 == 0 then bget l d (i / 2) else bget r d (i / 2)

def bset : BTree → ℕ → ℕ → ℕ → BTree
  | .z, 0, _, x => .nd x .z .z
  | .z, d + 1, i, x =>
      if i % 2 == 0 then .nd 0 (bset .z d (i / 2) x) .z
      else .nd 0 .z (bset .z d (i / 2) x)
  | .nd _ l r, 0, _, x => .nd x l r
  | .nd v l r, d + 1, i, x =>
      if i % 2 == 0 then .nd v (bset l d (i / 2) x) r
      else .nd v l (bset r d (i / 2) x)

def bsetS (t : BTree) (d i x : ℕ) : BTree :=
  strictNat x (bset t d i)

@[simp] lemma bsetS_eq (t : BTree) (d i x : ℕ) : bsetS t d i x = bset t d i x := by
  simp [bsetS]

private lemma bget_z (d i : ℕ) : bget .z d i = 0 := by cases d <;> rfl

private lemma bget_bset (t : BTree) (d i j x : ℕ) (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    bget (bset t d i x) d j = if i = j then x else bget t d j := by
  induction d generalizing t i j with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0 hj0
    cases t <;> simp [bset, bget]
  | succ d ih =>
    have hi' : i / 2 < 2 ^ d := by rw [Nat.pow_succ'] at hi; omega
    have hj' : j / 2 < 2 ^ d := by rw [Nat.pow_succ'] at hj; omega
    cases t with
    | z =>
      by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0 <;>
        simp [bset, bget, hpi, hpj, ih .z (i / 2) (j / 2) hi' hj'] <;>
        (try split_ifs) <;> omega
    | nd v l r =>
      by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0 <;>
        simp [bset, bget, hpi, hpj, ih _ (i / 2) (j / 2) hi' hj'] <;>
        (try split_ifs) <;> omega

/-- Invariant tying a depth-8 `BTree` to a length-`n` `List ℕ` (`n ≤ 256`). -/
def BTreeInv (n : ℕ) (t : BTree) (l : List ℕ) : Prop :=
  l.length = n ∧ ∀ q : Fin n, bget t 8 q.val = gd l q.val

private lemma bTreeInv_set {n : ℕ} (hn : n ≤ 256) (t : BTree) (l : List ℕ)
    (h : BTreeInv n t l) (q : Fin n) (x : ℕ) :
    BTreeInv n (bset t 8 q.val x) (l.set q.val x) := by
  refine ⟨by simp [h.1], fun r => ?_⟩
  have hq : q.val < 2 ^ 8 := by have := q.isLt; omega
  have hr : r.val < 2 ^ 8 := by have := r.isLt; omega
  rw [bget_bset t 8 q.val r.val x hq hr, gd_set l q.val r.val x (h.1 ▸ q.isLt), h.2 r]

/-- Recursive initializer building a depth-8 `BTree` from `f : ℕ → ℕ` over `[0, k)`. -/
def initBTree (f : ℕ → ℕ) : ℕ → BTree → BTree
  | 0, t => t
  | k + 1, t => initBTree f k (bset t 8 k (f k))

private lemma bget_initBTree (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ 256) (t : BTree) (q : ℕ) (hq : q < 256) :
    bget (initBTree f k t) 8 q = if q < k then f q else bget t 8 q := by
  induction k generalizing t with
  | zero => simp [initBTree]
  | succ k ih =>
    simp only [initBTree]
    rw [ih (by omega), bget_bset t 8 k q (f k) (by omega) (by omega)]
    by_cases hqk : q < k
    · simp [hqk, show q < k + 1 by omega]
    · by_cases heq : k = q
      · subst heq; simp
      · have hnot : ¬ (q < k + 1) := by omega
        simp [hqk, heq, hnot]

/-- Packed CX distinctness check. -/
def packedCxOK (codes : List ℕ) : Bool :=
  codes.all fun code => if code % 16 == 8 then ((code / 16) % 4096) != (code / 65536) else true

lemma packedCxOK_sound {n : ℕ} (C : CircuitH n) (hn : n ≤ 256)
    (h : packedCxOK (C.locs.map packOp) = true) : CXOkH C := by
  intro op hop c t hct
  subst hct
  unfold packedCxOK at h
  rw [List.all_eq_true] at h
  have hcLt : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
  have htLt : t.val < 4096 := lt_of_lt_of_le t.isLt (by omega)
  have hmem := h (packOp (.cx c t)) (List.mem_map_of_mem hop)
  have hmod : packOp (OpH.cx c t) % 16 = 8 := by simp [packOp]; omega
  have hq1 : (packOp (OpH.cx c t) / 16) % 4096 = c.val := by simp [packOp]; omega
  have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte, hq1, hq2, bne_iff_ne] at hmem
  exact fun hce => hmem (congrArg Fin.val hce)

def opTag {n : ℕ} : OpH n → ℕ
  | .prepZ _ => 0 | .prepX _ => 1 | .prepT _ => 2 | .hGate _ => 3
  | .sGate _ => 4 | .sdgGate _ => 5 | .xGate _ => 6 | .zGate _ => 7
  | .cx _ _ => 8 | .idle _ => 9 | .measZ _ => 10 | .measX _ => 11

def opQ1 {n : ℕ} : OpH n → ℕ
  | .cx c _ => c.val
  | op => match op.qubits with | q :: _ => q.val | [] => 0

private lemma packOp_mod {n : ℕ} (hn : n ≤ 256) (op : OpH n) :
    packOp op % 16 = opTag op ∧ (packOp op / 16) % 4096 = opQ1 op := by
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    simp [packOp, opTag, opQ1]; omega
  | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
    | idle q | measZ q | measX q =>
    have hq : q.val < 4096 := lt_of_lt_of_le q.isLt (by omega)
    simp [packOp, opTag, opQ1, OpH.qubits]; omega

/-- Packed single-pass `prepTOrder` checker. -/
def packedPrepTOrder : List ℕ → ℕ → Bool
  | [], _ => true
  | code :: rest, seen =>
      let tag := code % 16
      let q1 := (code / 16) % 4096
      if tag == 2 then !(seen.testBit q1) && packedPrepTOrder rest (seen ||| 2 ^ q1)
      else
        let m := if tag == 8 then (2 ^ q1) ||| (2 ^ (code / 65536)) else 2 ^ q1
        packedPrepTOrder rest (seen ||| m)

private lemma packedPrepTOrder_eq {n : ℕ} (hn : n ≤ 256) (ops : List (OpH n)) (seen : ℕ) :
    packedPrepTOrder (ops.map packOp) seen = fastPrepTOrder ops seen := by
  induction ops generalizing seen with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, packedPrepTOrder]
    obtain ⟨hm, hq1⟩ := packOp_mod hn op
    simp only [hm, hq1]
    cases op with
    | cx c t =>
      have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
      have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
      simp [opTag, opQ1, hq2, fastPrepTOrder, opMask, ih]
    | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
      | idle q | measZ q | measX q =>
      simp [opTag, opQ1, OpH.qubits, fastPrepTOrder, opMask, ih]

lemma packedPrepTOrder_sound {n : ℕ} (ops : List (OpH n)) (hn : n ≤ 256)
    (h : packedPrepTOrder (ops.map packOp) 0 = true) : prepTOrderOK ops = true := by
  rw [packedPrepTOrder_eq hn] at h
  exact fastPrepTOrder_sound ops h

def packedPrepTMask (codes : List ℕ) : ℕ :=
  codes.foldl (fun acc code => if code % 16 == 2 then acc ||| 2 ^ ((code / 16) % 4096) else acc) 0

private lemma packedPrepTMask_eq_aux {n : ℕ} (hn : n ≤ 256) (ops : List (OpH n)) (acc : ℕ) :
    (ops.map packOp).foldl (fun a code => if code % 16 == 2 then a ||| 2 ^ ((code / 16) % 4096) else a) acc =
      ops.foldl (fun a op => a ||| (if op.isPrepT then opMask op else 0)) acc := by
  induction ops generalizing acc with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨hm, hq1⟩ := packOp_mod hn op
    have hacc : (if (packOp op % 16 == 2) = true then acc ||| 2 ^ ((packOp op / 16) % 4096) else acc) =
        (acc ||| (if op.isPrepT then opMask op else 0)) := by
      rw [hm, hq1]
      cases op <;> simp [opTag, opQ1, OpH.isPrepT, opMask, OpH.qubits]
    rw [hacc]
    exact ih _

lemma packedPrepTMask_eq {n : ℕ} (hn : n ≤ 256) (ops : List (OpH n)) :
    packedPrepTMask (ops.map packOp) = prepTMask ops :=
  packedPrepTMask_eq_aux hn ops 0

def packedStepNH (st : ℕ × ℕ × Fin 4) (code : ℕ) : ℕ × ℕ × Fin 4 :=
  let (a, b, ph) := st
  let tag := code % 16
  let q1 := (code / 16) % 4096
  if tag == 8 then
    let t := code / 65536
    (if a.testBit q1 then a ^^^ 2 ^ t else a,
     if b.testBit t then b ^^^ 2 ^ q1 else b, ph)
  else if tag == 1 || tag == 3 || tag == 11 then
    (setB a q1 (b.testBit q1), setB b q1 (a.testBit q1),
     ph + if a.testBit q1 && b.testBit q1 then 2 else 0)
  else if tag == 4 then
    (a, if a.testBit q1 then b ^^^ 2 ^ q1 else b, ph + if a.testBit q1 then 1 else 0)
  else if tag == 5 then
    (a, if a.testBit q1 then b ^^^ 2 ^ q1 else b, ph + if a.testBit q1 then 3 else 0)
  else if tag == 6 then
    (a, b, ph + if b.testBit q1 then 2 else 0)
  else if tag == 7 then
    (a, b, ph + if a.testBit q1 then 2 else 0)
  else st

def packedIterNH (codes : List ℕ) (st : ℕ × ℕ × Fin 4) : ℕ × ℕ × Fin 4 :=
  codes.foldl packedStepNH st

private lemma packedStepNH_eq {n : ℕ} (hn : n ≤ 256) (st : ℕ × ℕ × Fin 4) (op : OpH n) :
    packedStepNH st (packOp op) = stepNH st op := by
  rcases st with ⟨a, b, ph⟩
  obtain ⟨hmod, hq1⟩ := packOp_mod hn op
  simp only [packedStepNH, hmod, hq1]
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
    simp [opTag, opQ1, hq2, stepNH, OpH.fxN, OpH.fzN, OpH.sg4N]
  | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
    | idle q | measZ q | measX q =>
    simp [opTag, opQ1, OpH.qubits, stepNH, OpH.fxN, OpH.fzN, OpH.sg4N]

lemma packedIterNH_eq {n : ℕ} (hn : n ≤ 256) (ops : List (OpH n)) (st : ℕ × ℕ × Fin 4) :
    packedIterNH (ops.map packOp) st = iterNH ops st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [packedIterNH, List.map_cons, List.foldl_cons, iterNH] at ih ⊢
    rw [packedStepNH_eq hn st op, ih]

/-- Packed witness check for `checkBadPairWitness`. -/
def maskInCode (code m : ℕ) : Bool :=
  let q1 := (code / 16) % 4096
  let mask := if code % 16 == 8 then (2 ^ q1) ||| (2 ^ (code / 65536)) else 2 ^ q1
  (m &&& mask) == m

private lemma maskInCode_sound {n : ℕ} (hn : n ≤ 256) (op : OpH n) (m : ℕ)
    (h : maskInCode (packOp op) m = true) : maskInQubits n op.qubits m = true := by
  unfold maskInCode at h
  simp only [beq_iff_eq] at h
  obtain ⟨hm, hq1⟩ := packOp_mod hn op
  have hmask : (if packOp op % 16 = 8 then 2 ^ ((packOp op / 16) % 4096) ||| 2 ^ (packOp op / 65536)
      else 2 ^ ((packOp op / 16) % 4096)) = opMask op := by
    rw [hm, hq1]
    cases op with
    | cx c t =>
      have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
      have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
      simp [opTag, opQ1, hq2, opMask]
    | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
      | idle q | measZ q | measX q =>
      simp [opTag, opQ1, OpH.qubits, opMask]
  rw [hmask] at h
  unfold maskInQubits
  rw [List.all_eq_true]
  intro i _
  by_cases htb : m.testBit i.val
  · have htb2 : (m &&& opMask op).testBit i.val = true := by rw [h]; exact htb
    rw [Nat.testBit_and, htb, Bool.true_and] at htb2
    simp [(testBit_opMask op i).mp htb2]
  · simp [htb]

def packedCheckBadPairWitness (n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (fixedOffset : ℕ) (codes : List ℕ) (k1 a1 b1 k2 a2 b2 : ℕ) : Bool :=
  if hk1 : k1 < codes.length then
    if hk2 : k2 < codes.length then
      k1 != k2 &&
      maskInCode codes[k1] a1 &&
      maskInCode codes[k1] b1 &&
      maskInCode codes[k2] a2 &&
      maskInCode codes[k2] b2 &&
      (let f1 := (packedIterNH (codes.drop (k1 + 1)) (a1, b1, 0)).1
       let f2 := (packedIterNH (codes.drop (k2 + 1)) (a2, b2, 0)).1
       let fsum := f1 ^^^ f2
       let outVal := detBitsN n outRows fsum ^^^ dec (detBitsN n synRows fsum)
       ((List.range outRows.length).drop fixedOffset).any fun idx => outVal.testBit idx)
    else false
  else false

lemma packedCheckBadPairWitness_sound {n : ℕ} (hn : n ≤ 256) (synRows outRows : List ℕ)
    (dec : ℕ → ℕ) (fixedOffset : ℕ) (ops : List (OpH n)) (k1 a1 b1 k2 a2 b2 : ℕ)
    (h : packedCheckBadPairWitness n synRows outRows dec fixedOffset (ops.map packOp)
      k1 a1 b1 k2 a2 b2 = true) :
    checkBadPairWitness n synRows outRows dec fixedOffset ops k1 a1 b1 k2 a2 b2 = true := by
  unfold packedCheckBadPairWitness at h
  unfold checkBadPairWitness
  simp only [List.length_map] at h
  split_ifs at h ⊢ with hk1 hk2
  simp only [Bool.and_eq_true, bne_iff_ne] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hne, ha1⟩, hb1⟩, ha2⟩, hb2⟩, hout⟩
  simp only [List.getElem_map] at ha1 hb1 ha2 hb2
  rw [← List.map_drop, packedIterNH_eq hn, ← List.map_drop, packedIterNH_eq hn] at hout
  exact ⟨⟨⟨⟨⟨hne, maskInCode_sound hn _ _ ha1⟩, maskInCode_sound hn _ _ hb1⟩,
    maskInCode_sound hn _ _ ha2⟩, maskInCode_sound hn _ _ hb2⟩, hout⟩

def packedCheckCollisionWitness (n : ℕ) (synRows outRows : List ℕ) (codes : List ℕ)
    (k1 a1 b1 k2 a2 b2 : ℕ) : Bool :=
  if hk1 : k1 < codes.length then
    if hk2 : k2 < codes.length then
      maskInCode codes[k1] a1 &&
      maskInCode codes[k1] b1 &&
      maskInCode codes[k2] a2 &&
      maskInCode codes[k2] b2 &&
      (let f1 := (packedIterNH (codes.drop (k1 + 1)) (a1, b1, 0)).1
       let f2 := (packedIterNH (codes.drop (k2 + 1)) (a2, b2, 0)).1
       detBitsN n synRows f1 == detBitsN n synRows f2 &&
       detBitsN n outRows f1 != detBitsN n outRows f2)
    else false
  else false

lemma packedCheckCollisionWitness_sound {n : ℕ} (hn : n ≤ 256) (synRows outRows : List ℕ)
    (ops : List (OpH n)) (k1 a1 b1 k2 a2 b2 : ℕ)
    (h : packedCheckCollisionWitness n synRows outRows (ops.map packOp) k1 a1 b1 k2 a2 b2 = true) :
    checkCollisionWitness n synRows outRows ops k1 a1 b1 k2 a2 b2 = true := by
  unfold packedCheckCollisionWitness at h
  unfold checkCollisionWitness
  simp only [List.length_map] at h
  split_ifs at h ⊢ with hk1 hk2
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩, hres⟩
  simp only [List.getElem_map] at ha1 hb1 ha2 hb2
  rw [← List.map_drop, packedIterNH_eq hn, ← List.map_drop, packedIterNH_eq hn] at hres
  exact ⟨⟨⟨⟨maskInCode_sound hn _ _ ha1, maskInCode_sound hn _ _ hb1⟩,
    maskInCode_sound hn _ _ ha2⟩, maskInCode_sound hn _ _ hb2⟩, hres⟩

/-- Packed vectorized propagation state `BTree × BTree × ℕ × ℕ`. -/
abbrev PVSt := BTree × BTree × ℕ × ℕ

def PVecInv (n : ℕ) (pv : PVSt) (v : VSt) : Prop :=
  BTreeInv n pv.1 v.1 ∧ BTreeInv n pv.2.1 v.2.1 ∧ pv.2.2.1 = v.2.2.1 ∧ pv.2.2.2 = v.2.2.2

def packedVecInitAB (n : ℕ) (aList bList : List ℕ) : PVSt :=
  (initBTree (colN aList) n .z, initBTree (colN bList) n .z, 0, 0)

def packedVecInit (n : ℕ) (certs : List ℕ) : PVSt :=
  (.z, initBTree (colN certs) n .z, 0, 0)

private lemma packedVecInitAB_inv {n : ℕ} (hn : n ≤ 256) (aList bList : List ℕ) :
    PVecInv n (packedVecInitAB n aList bList) (vecInitAB n aList bList) := by
  refine ⟨⟨by simp [vecInitAB], fun q => ?_⟩, ⟨by simp [vecInitAB], fun q => ?_⟩, rfl, rfl⟩
  · simp [packedVecInitAB, vecInitAB, gd, bget_initBTree _ n hn .z q.val (by omega), q.isLt]
  · simp [packedVecInitAB, vecInitAB, gd, bget_initBTree _ n hn .z q.val (by omega), q.isLt]

private lemma packedVecInit_inv {n : ℕ} (hn : n ≤ 256) (certs : List ℕ) :
    PVecInv n (packedVecInit n certs) (vecInit n certs) := by
  refine ⟨⟨by simp [vecInit], fun q => ?_⟩, ⟨by simp [vecInit], fun q => ?_⟩, rfl, rfl⟩
  · simp [packedVecInit, vecInit, gd, bget_z]
  · simp [packedVecInit, vecInit, gd, bget_initBTree _ n hn .z q.val (by omega), q.isLt]

def packedVecStep (st : PVSt) (code : ℕ) : PVSt :=
  let (ax, bz, ph0, ph1) := st
  let tag := code % 16
  let q1 := (code / 16) % 4096
  if tag == 8 then
    let t := code / 65536
    (bsetS ax 8 t (bget ax 8 t ^^^ bget ax 8 q1),
     bsetS bz 8 q1 (bget bz 8 q1 ^^^ bget bz 8 t), ph0, ph1)
  else if tag == 1 || tag == 3 || tag == 11 then
    strictNat (bget ax 8 q1) fun aq =>
    strictNat (bget bz 8 q1) fun bq =>
    (bsetS ax 8 q1 bq, bsetS bz 8 q1 aq, ph0, ph1 ^^^ (aq &&& bq))
  else if tag == 4 then
    strictNat (bget ax 8 q1) fun aq =>
    (ax, bsetS bz 8 q1 (bget bz 8 q1 ^^^ aq), ph0 ^^^ aq, ph1 ^^^ (ph0 &&& aq))
  else if tag == 5 then
    strictNat (bget ax 8 q1) fun aq =>
    (ax, bsetS bz 8 q1 (bget bz 8 q1 ^^^ aq), ph0 ^^^ aq, ph1 ^^^ aq ^^^ (ph0 &&& aq))
  else if tag == 6 then
    (ax, bz, ph0, ph1 ^^^ bget bz 8 q1)
  else if tag == 7 then
    (ax, bz, ph0, ph1 ^^^ bget ax 8 q1)
  else st

def packedVecIter (codes : List ℕ) (st : PVSt) : PVSt :=
  codes.foldl packedVecStep st

private lemma packedVecStep_preserves {n : ℕ} (hn : n ≤ 256) (pv : PVSt) (v : VSt)
    (op : OpH n) (h : PVecInv n pv v) :
    PVecInv n (packedVecStep pv (packOp op)) (vecStep v op) := by
  rcases pv with ⟨pax, pbz, pph0, pph1⟩
  rcases v with ⟨ax, bz, ph0, ph1⟩
  rcases h with ⟨hax, hbz, rfl, rfl⟩
  obtain ⟨hmod, hq1⟩ := packOp_mod hn op
  simp only [packedVecStep, hmod, hq1, strictNat_eq, bsetS_eq]
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
    simp only [opTag, opQ1, hq2, beq_self_eq_true, ↓reduceIte, vecStep]
    rw [hax.2 t, hax.2 c, hbz.2 c, hbz.2 t]
    exact ⟨bTreeInv_set hn pax ax hax t _, bTreeInv_set hn pbz bz hbz c _, rfl, rfl⟩
  | prepX q | hGate q | measX q =>
    simp only [opTag, opQ1, OpH.qubits, vecStep]
    rw [hax.2 q, hbz.2 q]
    exact ⟨bTreeInv_set hn pax ax hax q _, bTreeInv_set hn pbz bz hbz q _, rfl, rfl⟩
  | sGate q | sdgGate q =>
    simp only [opTag, opQ1, OpH.qubits, vecStep]
    rw [hax.2 q, hbz.2 q]
    exact ⟨hax, bTreeInv_set hn pbz bz hbz q _, rfl, rfl⟩
  | xGate q =>
    simp only [opTag, opQ1, OpH.qubits, vecStep]
    rw [hbz.2 q]
    exact ⟨hax, hbz, rfl, rfl⟩
  | zGate q =>
    simp only [opTag, opQ1, OpH.qubits, vecStep]
    rw [hax.2 q]
    exact ⟨hax, hbz, rfl, rfl⟩
  | prepZ q | prepT q | idle q | measZ q =>
    simp only [opTag]
    exact ⟨hax, hbz, rfl, rfl⟩

private lemma packedVecIter_preserves {n : ℕ} (hn : n ≤ 256) (ops : List (OpH n))
    (pv : PVSt) (v : VSt) (h : PVecInv n pv v) :
    PVecInv n (packedVecIter (ops.map packOp) pv) (vecIter ops v) := by
  induction ops generalizing pv v with
  | nil => exact h
  | cons op rest ih =>
    simp only [packedVecIter, List.map_cons, List.foldl_cons, vecIter] at ih ⊢
    exact ih _ _ (packedVecStep_preserves hn pv v op h)

def bTreeAllZero (n : ℕ) (t : BTree) : Bool :=
  (List.range n).all fun q => bget t 8 q == 0

def bTreeEqColN (n : ℕ) (t : BTree) (rows : List ℕ) : Bool :=
  (List.range n).all fun q => bget t 8 q == colN rows q

private lemma bTreeAllZero_sound {n : ℕ} (t : BTree) (l : List ℕ) (hinv : BTreeInv n t l)
    (hz : bTreeAllZero n t = true) : l.all (· == 0) = true := by
  unfold bTreeAllZero at hz
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hz ⊢
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hin : i < n := hinv.1 ▸ hi
  have h1 := hz i hin
  rw [hinv.2 ⟨i, hin⟩] at h1
  simpa [gd, List.getD_eq_getElem?_getD, hi] using h1

private lemma bTreeEqColN_sound {n : ℕ} (t : BTree) (l rows : List ℕ) (hinv : BTreeInv n t l)
    (heq : bTreeEqColN n t rows = true) : (l == (List.range n).map (colN rows)) = true := by
  unfold bTreeEqColN at heq
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at heq
  rw [beq_iff_eq]
  apply List.ext_getElem
  · simp [hinv.1]
  · intro i hi1 hi2
    have hin : i < n := hinv.1 ▸ hi1
    simp only [List.getElem_map, List.getElem_range]
    have h1 := heq i hin
    rw [hinv.2 ⟨i, hin⟩] at h1
    simpa [gd, List.getD_eq_getElem?_getD, hi1] using h1

/-- Packed chunked vectorized `detsOK` verifier using `BTree` (`≤ 60` rows per batch). -/
def packedVecDetsOKHBlock (n : ℕ) (codes : List ℕ) (pt twoPowN : ℕ) (rows certs : List ℕ) : Bool :=
  rows.length == certs.length &&
  rows.all (fun r => Nat.blt r twoPowN) &&
  certs.all (fun c => Nat.blt c twoPowN && (c &&& pt) == 0) &&
  let pv := packedVecIter codes (packedVecInit n certs)
  bTreeAllZero n pv.1 && bTreeEqColN n pv.2.1 rows && pv.2.2.1 == 0 && pv.2.2.2 == 0

def packedVecDetsOKHLoop (n : ℕ) (codes : List ℕ) (pt twoPowN : ℕ) :
    ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | _ + 1, [], _ :: _ => false
  | _ + 1, _ :: _, [] => false
  | fuel + 1, r :: rs, c :: cs =>
      let rChunk := (r :: rs).take 60
      let cChunk := (c :: cs).take 60
      packedVecDetsOKHBlock n codes pt twoPowN rChunk cChunk &&
        packedVecDetsOKHLoop n codes pt twoPowN fuel ((r :: rs).drop 60) ((c :: cs).drop 60)

def packedVecDetsOKH (n : ℕ) (codes rows certs : List ℕ) : Bool :=
  packedPrepTOrder codes 0 &&
  rows.length == certs.length &&
  packedVecDetsOKHLoop n codes (packedPrepTMask codes) (2 ^ n) (rows.length + 1) rows certs

private lemma packedVecDetsOKHBlock_sound {n : ℕ} (hn : n ≤ 256) (L : List (OpH n))
    (rows certs : List ℕ)
    (h : packedVecDetsOKHBlock n (L.map packOp) (prepTMask L) (2 ^ n) rows certs = true) :
    vecDetsOKHBlock L (prepTMask L) (2 ^ n) rows certs = true := by
  unfold packedVecDetsOKHBlock at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hrowsLt⟩, hcerts⟩, ⟨⟨⟨hz, heqc⟩, hph0⟩, hph1⟩⟩
  have hinv := packedVecIter_preserves hn L _ _ (packedVecInit_inv hn certs)
  unfold vecDetsOKHBlock
  dsimp only
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hlen, hrowsLt⟩, hcerts⟩,
    ⟨⟨⟨bTreeAllZero_sound _ _ hinv.1 hz, bTreeEqColN_sound _ _ rows hinv.2.1 heqc⟩,
      hinv.2.2.1 ▸ hph0⟩, hinv.2.2.2 ▸ hph1⟩⟩

private lemma packedVecDetsOKHLoop_sound {n : ℕ} (hn : n ≤ 256) (L : List (OpH n)) :
    ∀ (fuel : ℕ) (rows certs : List ℕ),
      packedVecDetsOKHLoop n (L.map packOp) (prepTMask L) (2 ^ n) fuel rows certs = true →
      vecDetsOKHLoop L (prepTMask L) (2 ^ n) fuel rows certs = true := by
  intro fuel
  induction fuel with
  | zero => intro rows certs h; simp [packedVecDetsOKHLoop] at h
  | succ fuel ih =>
    intro rows certs h
    cases rows with
    | nil =>
      cases certs
      · rfl
      · simp [packedVecDetsOKHLoop] at h
    | cons r rs =>
      cases certs with
      | nil => simp [packedVecDetsOKHLoop] at h
      | cons c cs =>
        simp only [packedVecDetsOKHLoop, vecDetsOKHLoop, Bool.and_eq_true] at h ⊢
        exact ⟨packedVecDetsOKHBlock_sound hn L _ _ h.1, ih _ _ h.2⟩

/-- Soundness of packed vectorized detector check relative to `detsOKH`. -/
theorem packedVecDetsOKH_sound {n : ℕ} (hn : n ≤ 256) (L : List (OpH n)) (rows certs : List ℕ)
    (h : packedVecDetsOKH n (L.map packOp) rows certs = true) : detsOKH L rows certs = true := by
  unfold packedVecDetsOKH at h
  rw [packedPrepTOrder_eq hn, packedPrepTMask_eq hn] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hord, hlen⟩, hloop⟩
  apply vecDetsOKH_sound
  unfold vecDetsOKH
  simp only [Bool.and_eq_true]
  exact ⟨⟨hord, hlen⟩, packedVecDetsOKHLoop_sound hn L (rows.length + 1) rows certs hloop⟩

def bRowFromColsAux (t : BTree) (idx : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let prev := bRowFromColsAux t idx k
      if (bget t 8 k).testBit idx then prev ||| 2 ^ k else prev

private lemma bRowFromColsAux_eq {n : ℕ} (t : BTree) (cols : List ℕ) (hinv : BTreeInv n t cols)
    (idx k : ℕ) (hk : k ≤ n) :
    bRowFromColsAux t idx k = rowFromColsAux cols idx k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bRowFromColsAux, rowFromColsAux, ih (by omega), hinv.2 ⟨k, hk⟩]

/-- Extract qubit index list (`[c, t]` or `[q]`) from a packed operation code (`n ≤ 256`). -/
def codeQubits (code : ℕ) : List ℕ :=
  if code % 16 == 8 then [(code / 16) % 4096, code / 65536] else [(code / 16) % 4096]

private lemma codeQubits_eq {n : ℕ} (hn : n ≤ 256) (op : OpH n) :
    codeQubits (packOp op) = op.qubits.map Fin.val := by
  obtain ⟨hm, hq1⟩ := packOp_mod hn op
  simp only [codeQubits, hm, hq1]
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
    simp [opTag, opQ1, hq2, OpH.qubits]
  | prepZ q | prepX q | prepT q | hGate q | sGate q | sdgGate q | xGate q | zGate q
    | idle q | measZ q | measX q =>
    simp [opTag, opQ1, OpH.qubits]

def paulisOnNatQubits : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | q :: qs => (paulisOnNatQubits qs).flatMap fun (a, b) =>
      [(a, b), (a ^^^ 2 ^ q, b), (a, b ^^^ 2 ^ q), (a ^^^ 2 ^ q, b ^^^ 2 ^ q)]

private lemma paulisOnNatQubits_eq {n : ℕ} (qs : List (Fin n)) :
    paulisOnNatQubits (qs.map Fin.val) = paulisOnQubits n qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, paulisOnNatQubits, paulisOnQubits, ih]

/-- Column-tree detector parity evaluator: XORs `bget t 8 k` for set bits `k < bound` of `u`. -/
def xorColTree (t : BTree) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      strictNat (xorColTree t u k) fun prev =>
      if u.testBit k then strictNat (bget t 8 k) fun c => prev ^^^ c else prev

private lemma xorColTree_eq_aux {n : ℕ} (t : BTree) (rows : List ℕ)
    (ht : ∀ k < n, bget t 8 k = colN rows k) (u k : ℕ) (hk : k ≤ n) :
    xorColTree t u k = detBits rows (toPat n (u % 2 ^ k)) := by
  induction k with
  | zero => simp [xorColTree, Nat.mod_one, toPat_zero, detBits_zero]
  | succ k ih =>
    have hkn : k < n := by omega
    have hpat : toPat n (u % 2 ^ (k + 1)) =
        toPat n (u % 2 ^ k) + (if u.testBit k then single ⟨k, hkn⟩ else 0) := by
      funext i
      simp only [toPat, Pi.add_apply, Nat.testBit_mod_two_pow]
      by_cases hlt : i.val < k
      · have hne : i ≠ ⟨k, hkn⟩ := fun h => by
          have hv : i.val = k := congrArg Fin.val h
          omega
        have hlt1 : i.val < k + 1 := by omega
        have h0 : (if u.testBit k = true then single ⟨k, hkn⟩ else 0) i = 0 := by
          split_ifs <;> simp [single, hne]
        simp only [decide_eq_true hlt, decide_eq_true hlt1, Bool.true_and, h0, add_zero]
      · by_cases heq : i.val = k
        · have hie : i = ⟨k, hkn⟩ := Fin.ext heq
          subst hie
          simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Nat.lt_succ_self, decide_true, Bool.true_and, zero_add]
          cases u.testBit k <;> simp [single]
        · have hn1 : ¬(i.val < k + 1) := by omega
          have hne : i ≠ ⟨k, hkn⟩ := fun h => heq (congrArg Fin.val h)
          have h0 : (if u.testBit k = true then single ⟨k, hkn⟩ else 0) i = 0 := by
            split_ifs <;> simp [single, hne]
          simp only [decide_eq_false hlt, decide_eq_false hn1, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, h0, add_zero]
    rw [hpat, detBits_add]
    simp only [xorColTree, strictNat_eq, ih (by omega), ht k hkn, colN_eq rows ⟨k, hkn⟩]
    cases u.testBit k <;> simp [detBits_zero]

private lemma xorColTree_eq {n : ℕ} (hn : n ≤ 256) (rows : List ℕ) (u : ℕ) :
    xorColTree (initBTree (colN rows) n .z) u n = detBitsN n rows u := by
  have ht : ∀ k < n, bget (initBTree (colN rows) n .z) 8 k = colN rows k := fun k hk => by
    simp [bget_initBTree (colN rows) n hn .z k (by omega), hk]
  rw [xorColTree_eq_aux _ rows ht u n le_rfl, ← detBits_toPat]
  congr 1
  funext i
  simp [toPat, Nat.testBit_mod_two_pow, i.isLt]

/-- Packed vectorized `checkLocCoset` using `BTree`, `packedVecIter`, and column-tree syndromes. -/
def packedCheckLocCosetT (n : ℕ) (codes : List ℕ) (synTree outTree : BTree) (dec : ℕ → ℕ)
    (spec : LocCosetSpec) : Bool :=
  if h : spec.locIdx < codes.length then
    let twoPowN := 2 ^ n
    let pref := codes.take (spec.locIdx + 1)
    let suff := codes.drop (spec.locIdx + 1)
    let code := codes[spec.locIdx]
    let ptPref := packedPrepTMask pref
    let ptSuff := packedPrepTMask suff
    let boundsOK :=
      spec.members.all (fun e => Nat.blt e.2.2.2 twoPowN && (e.2.2.2 &&& ptPref) == 0) &&
      spec.reps.all (fun r => Nat.blt r.1 twoPowN && Nat.blt r.2 twoPowN &&
        (r.1 &&& ptSuff) == 0 && (r.2 &&& ptSuff) == 0)
    let covOK := (paulisOnNatQubits (codeQubits code)).all fun (a, b) =>
      spec.members.any fun e => e.1 == a && e.2.1 == b
    let vm := packedVecIter pref (packedVecInit n (spec.members.map (·.2.2.2)))
    let memOK := strictBTree vm.1 fun vm1 => strictBTree vm.2.1 fun vm2 =>
      spec.members.zipIdx.all fun ((a, b, repIdx, _zCert), idx) =>
        if hr : repIdx < spec.reps.length then
          let rep := spec.reps[repIdx]
          strictNat (bRowFromColsAux vm1 idx n) fun rx =>
          strictNat (bRowFromColsAux vm2 idx n) fun rz =>
          rx == (a ^^^ rep.1) && rz == (b ^^^ rep.2)
        else false
    let vr := packedVecIter suff (packedVecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))
    strictBTree vr.1 fun vr1 =>
      let pairs := (List.range spec.reps.length).map fun idx =>
        strictNat (bRowFromColsAux vr1 idx n) fun res1 =>
        strictNat (xorColTree synTree res1 n) fun s =>
        (s, xorColTree outTree res1 n)
      let synList := pairs.map Prod.fst
      let repOK := pairs.all fun p => dec p.1 == p.2
      boundsOK && covOK && memOK && repOK && listAllDistinct synList
  else false

def packedCheckLocCosets (n : ℕ) (codes synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (specs : List LocCosetSpec) : Bool :=
  let synTree := initBTree (colN synRows) n .z
  let outTree := initBTree (colN outRows) n .z
  strictBTree synTree fun st => strictBTree outTree fun ot =>
    specs.all (packedCheckLocCosetT n codes st ot dec)

private lemma packedCheckLocCosetT_sound (n : ℕ) (hn : n ≤ 256) (ops : List (OpH n))
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (spec : LocCosetSpec)
    (h : packedCheckLocCosetT n (ops.map packOp)
      (initBTree (colN synRows) n .z) (initBTree (colN outRows) n .z) dec spec = true) :
    checkLocCoset n ops synRows outRows dec spec = true := by
  apply vecCheckLocCoset_sound
  unfold packedCheckLocCosetT at h
  unfold vecCheckLocCoset
  simp only [List.length_map] at h
  split_ifs at h ⊢ with hk
  simp only [List.getElem_map, codeQubits_eq hn, paulisOnNatQubits_eq,
    ← List.map_take, ← List.map_drop, packedPrepTMask_eq hn, strictBTree_eq, strictNat_eq,
    List.map_map, List.all_map, Function.comp_def, xorColTree_eq hn] at h
  have hvm := packedVecIter_preserves hn (ops.take (spec.locIdx + 1)) _ _
    (packedVecInit_inv hn (spec.members.map (·.2.2.2)))
  have hvr := packedVecIter_preserves hn (ops.drop (spec.locIdx + 1)) _ _
    (packedVecInitAB_inv hn (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))
  have hvm1 : ∀ idx, bRowFromColsAux
      (packedVecIter ((ops.take (spec.locIdx + 1)).map packOp)
        (packedVecInit n (spec.members.map (·.2.2.2)))).1 idx n =
      rowFromColsAux (vecIter (ops.take (spec.locIdx + 1))
        (vecInit n (spec.members.map (·.2.2.2)))).1 idx n :=
    fun idx => bRowFromColsAux_eq _ _ hvm.1 idx n le_rfl
  have hvm2 : ∀ idx, bRowFromColsAux
      (packedVecIter ((ops.take (spec.locIdx + 1)).map packOp)
        (packedVecInit n (spec.members.map (·.2.2.2)))).2.1 idx n =
      rowFromColsAux (vecIter (ops.take (spec.locIdx + 1))
        (vecInit n (spec.members.map (·.2.2.2)))).2.1 idx n :=
    fun idx => bRowFromColsAux_eq _ _ hvm.2.1 idx n le_rfl
  have hvr1 : ∀ idx, bRowFromColsAux
      (packedVecIter ((ops.drop (spec.locIdx + 1)).map packOp)
        (packedVecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))).1 idx n =
      rowFromColsAux (vecIter (ops.drop (spec.locIdx + 1))
        (vecInitAB n (spec.reps.map Prod.fst) (spec.reps.map Prod.snd))).1 idx n :=
    fun idx => bRowFromColsAux_eq _ _ hvr.1 idx n le_rfl
  simpa only [hvm1, hvm2, hvr1] using h

theorem packedCheckLocCosets_sound (n : ℕ) (hn : n ≤ 256) (ops : List (OpH n))
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (specs : List LocCosetSpec)
    (h : packedCheckLocCosets n (ops.map packOp) synRows outRows dec specs = true) :
    specs.all (checkLocCoset n ops synRows outRows dec) = true := by
  unfold packedCheckLocCosets at h
  simp only [strictBTree_eq, List.all_eq_true] at h ⊢
  exact fun s hs => packedCheckLocCosetT_sound n hn ops synRows outRows dec s (h s hs)

/-! ### Packed `BTree` backward DP (`packedChkFHLUT` and `packedChkFHLUTMask`) -/

abbrev BDSt := BTree × BTree

def BDInv (n : ℕ) (bt : BDSt) (st : DSt) : Prop :=
  BTreeInv n bt.1 st.1 ∧ BTreeInv n bt.2 st.2

def dpInitB (n : ℕ) (rows : List ℕ) : BDSt :=
  (initBTree (colN rows) n .z, .z)

private lemma bdInv_init {n : ℕ} (hn : n ≤ 256) (rows : List ℕ) :
    BDInv n (dpInitB n rows) (dpInit n rows) := by
  refine ⟨⟨by simp [dpInit], fun q => ?_⟩, ⟨by simp [dpInit], fun q => ?_⟩⟩
  · simp [dpInitB, dpInit, gd, bget_initBTree _ n hn .z q.val (by omega), q.isLt]
  · simp [dpInitB, dpInit, gd, bget_z]

def dpStepB (code : ℕ) (st : BDSt) : BDSt :=
  let tag := code % 16
  let q1 := (code / 16) % 4096
  if tag == 8 then
    let t := code / 65536
    (bsetS st.1 8 q1 (bget st.1 8 q1 ^^^ bget st.1 8 t),
     bsetS st.2 8 t (bget st.2 8 t ^^^ bget st.2 8 q1))
  else if tag == 1 || tag == 3 || tag == 11 then
    (bsetS st.1 8 q1 (bget st.2 8 q1), bsetS st.2 8 q1 (bget st.1 8 q1))
  else if tag == 4 || tag == 5 then
    (bsetS st.1 8 q1 (bget st.1 8 q1 ^^^ bget st.2 8 q1), st.2)
  else st

private lemma bdInv_step {n : ℕ} (hn : n ≤ 256) (op : OpH n) (bt : BDSt) (st : DSt)
    (h : BDInv n bt st) : BDInv n (dpStepB (packOp op) bt) (dpStepH op st) := by
  obtain ⟨hmod, hq1⟩ := packOp_mod hn op
  simp only [dpStepB, hmod, hq1, bsetS_eq]
  cases op with
  | cx c t =>
    have hc : c.val < 4096 := lt_of_lt_of_le c.isLt (by omega)
    have hq2 : packOp (OpH.cx c t) / 65536 = t.val := by simp [packOp]; omega
    simp only [opTag, opQ1, hq2, beq_self_eq_true, ↓reduceIte, dpStepH]
    rw [h.1.2 c, h.1.2 t, h.2.2 t, h.2.2 c]
    exact ⟨bTreeInv_set hn bt.1 st.1 h.1 c _, bTreeInv_set hn bt.2 st.2 h.2 t _⟩
  | prepX q | hGate q | measX q =>
    simp only [opTag, opQ1, OpH.qubits, dpStepH]
    rw [h.2.2 q, h.1.2 q]
    exact ⟨bTreeInv_set hn bt.1 st.1 h.1 q _, bTreeInv_set hn bt.2 st.2 h.2 q _⟩
  | sGate q | sdgGate q =>
    simp only [opTag, opQ1, OpH.qubits, dpStepH]
    rw [h.1.2 q, h.2.2 q]
    exact ⟨bTreeInv_set hn bt.1 st.1 h.1 q _, h.2⟩
  | prepZ q | prepT q | xGate q | zGate q | idle q | measZ q =>
    simp only [opTag]
    exact h

def effPairListB (stS stO : BDSt) : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | q :: qs => (effPairListB stS stO qs).flatMap fun p =>
      strictNat (bget stS.1 8 q) fun xs =>
      strictNat (bget stO.1 8 q) fun xo =>
      strictNat (bget stS.2 8 q) fun zs =>
      strictNat (bget stO.2 8 q) fun zo =>
      [(p.1, p.2), (p.1 ^^^ xs, p.2 ^^^ xo), (p.1 ^^^ zs, p.2 ^^^ zo),
       (p.1 ^^^ xs ^^^ zs, p.2 ^^^ xo ^^^ zo)]

private lemma effPairListB_eq {n : ℕ} (btS btO : BDSt) (stS stO : DSt)
    (hS : BDInv n btS stS) (hO : BDInv n btO stO) (qs : List (Fin n)) :
    effPairListB btS btO (qs.map Fin.val) = effPairList stS stO qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, effPairListB, effPairList, ih, strictNat_eq,
      hS.1.2 q, hS.2.2 q, hO.1.2 q, hO.2.2 q]

def packedChkFHLUT (n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ) :
    List ℕ → Bool × BDSt × BDSt
  | [] => (true, dpInitB n synRows, dpInitB n outRows)
  | code :: rest =>
      let r := packedChkFHLUT n synRows outRows dec rest
      (r.1 && (effPairListB r.2.1 r.2.2 (codeQubits code)).all (fun p => dec p.1 == p.2),
       dpStepB code r.2.1, dpStepB code r.2.2)

private lemma packedChkFHLUT_aux {n : ℕ} (hn : n ≤ 256) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (ops : List (OpH n)) :
    (packedChkFHLUT n synRows outRows dec (ops.map packOp)).1 =
      (chkFHLUT n synRows outRows dec ops).1 ∧
    BDInv n (packedChkFHLUT n synRows outRows dec (ops.map packOp)).2.1
      (chkFHLUT n synRows outRows dec ops).2.1 ∧
    BDInv n (packedChkFHLUT n synRows outRows dec (ops.map packOp)).2.2
      (chkFHLUT n synRows outRows dec ops).2.2 := by
  induction ops with
  | nil => exact ⟨rfl, bdInv_init hn synRows, bdInv_init hn outRows⟩
  | cons op rest ih =>
    obtain ⟨ih1, ihS, ihO⟩ := ih
    simp only [List.map_cons, packedChkFHLUT, chkFHLUT, codeQubits_eq hn,
      effPairListB_eq _ _ _ _ ihS ihO, ih1]
    exact ⟨trivial, bdInv_step hn op _ _ ihS, bdInv_step hn op _ _ ihO⟩

theorem packedChkFHLUT_sound {n : ℕ} (hn : n ≤ 256) (synRows outRows : List ℕ) (dec : ℕ → ℕ)
    (ops : List (OpH n)) (h : (packedChkFHLUT n synRows outRows dec (ops.map packOp)).1 = true) :
    (chkFHLUT n synRows outRows dec ops).1 = true := by
  rwa [← (packedChkFHLUT_aux hn synRows outRows dec ops).1]

def packedChkFHLUTMaskAux (n : ℕ) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) : List ℕ → Bool × BDSt × BDSt
  | [] => (true, dpInitB n synRows, dpInitB n outRows)
  | code :: rest =>
      let r := packedChkFHLUTMaskAux n skipIdxs (idx + 1) synRows outRows dec rest
      let okLoc := skipIdxs.elem idx ||
        (effPairListB r.2.1 r.2.2 (codeQubits code)).all (fun p => dec p.1 == p.2)
      (r.1 && okLoc, dpStepB code r.2.1, dpStepB code r.2.2)

def packedChkFHLUTMask (n : ℕ) (skipIdxs : List ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (codes : List ℕ) : Bool × BDSt × BDSt :=
  packedChkFHLUTMaskAux n skipIdxs 0 synRows outRows dec codes

private lemma packedChkFHLUTMask_aux {n : ℕ} (hn : n ≤ 256) (skipIdxs : List ℕ) (idx : ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n)) :
    (packedChkFHLUTMaskAux n skipIdxs idx synRows outRows dec (ops.map packOp)).1 =
      (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec ops).1 ∧
    BDInv n (packedChkFHLUTMaskAux n skipIdxs idx synRows outRows dec (ops.map packOp)).2.1
      (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec ops).2.1 ∧
    BDInv n (packedChkFHLUTMaskAux n skipIdxs idx synRows outRows dec (ops.map packOp)).2.2
      (chkFHLUTMaskAux n skipIdxs idx synRows outRows dec ops).2.2 := by
  induction ops generalizing idx with
  | nil => exact ⟨rfl, bdInv_init hn synRows, bdInv_init hn outRows⟩
  | cons op rest ih =>
    obtain ⟨ih1, ihS, ihO⟩ := ih (idx + 1)
    simp only [List.map_cons, packedChkFHLUTMaskAux, chkFHLUTMaskAux, codeQubits_eq hn,
      effPairListB_eq _ _ _ _ ihS ihO, ih1]
    exact ⟨trivial, bdInv_step hn op _ _ ihS, bdInv_step hn op _ _ ihO⟩

theorem packedChkFHLUTMask_sound {n : ℕ} (hn : n ≤ 256) (skipIdxs : List ℕ)
    (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n))
    (h : (packedChkFHLUTMask n skipIdxs synRows outRows dec (ops.map packOp)).1 = true) :
    (chkFHLUTMask n skipIdxs synRows outRows dec ops).1 = true := by
  unfold chkFHLUTMask
  rwa [← (packedChkFHLUTMask_aux hn skipIdxs 0 synRows outRows dec ops).1]

end PackedCheckers

end HR
end FTQC
