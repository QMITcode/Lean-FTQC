/-
# Level 2: reachable patterns

`Reach C1 k v`: the pattern pair `v` at the end of the first `k` macro steps of `conc C1` is the
propagation of a Z-type pattern from the start. Reachable patterns are closed under sums
(`reach_add`, `reach_sum`) and under one more macro step (`reach_step`).

* `reach_fresh`: a Z-type pattern on qubits prepared in macro step `k` is reachable at the start
  of the step (nothing touches them before).
* `reach_persist`: a pattern on qubits measured in macro step `k`, reachable after that step, is
  reachable at the end (nothing touches them afterwards).
-/
import FTQC.Level2.MacroStruct

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} (C1 : Circuit n1) [NeZero (concN C1)]

/-- the located locations of the macro steps of `conc C1` -/
abbrev MLs : List (List (Op n1 × ℕ)) := macroLocs n1 0 (macroList C1)

/-- the operations of the first `k` macro steps -/
def opsB (k : ℕ) : List (Op (concN C1)) := (((MLs C1).take k).map Mf).flatten

/-- the patterns reachable after `k` macro steps from a Z-type start -/
def Reach (k : ℕ) (v : Pat (concN C1) × Pat (concN C1)) : Prop :=
  ∃ z : Pat (concN C1), propPat (opsB C1 k) (0, z) = v

lemma propPat_zero' {n : ℕ} (ops : List (Op n)) : propPat ops (0 : Pat n × Pat n) = 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [propPat_cons, Op.fwd_zero, ih]

lemma reach_zero (k : ℕ) : Reach C1 k 0 := ⟨0, by
  rw [show ((0 : Pat (concN C1)), (0 : Pat (concN C1))) = 0 from rfl, propPat_zero']⟩

lemma reach_add (k : ℕ) (u v : Pat (concN C1) × Pat (concN C1)) (hu : Reach C1 k u)
    (hv : Reach C1 k v) : Reach C1 k (u + v) := by
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨z', rfl⟩ := hv
  refine ⟨z + z', ?_⟩
  rw [← propPat_add]
  congr 1

lemma reach_sum (k : ℕ) (l : List (Pat (concN C1) × Pat (concN C1)))
    (h : ∀ x ∈ l, Reach C1 k x) : Reach C1 k l.sum := by
  induction l with
  | nil => exact reach_zero C1 k
  | cons x l ih =>
    rw [List.sum_cons]
    exact reach_add C1 k _ _ (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

lemma opsB_succ (k : ℕ) (hk : k < (MLs C1).length) :
    opsB C1 (k + 1) = opsB C1 k ++ Mf (MLs C1)[k] := by
  simp only [opsB, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]

lemma reach_step (k : ℕ) (hk : k < (MLs C1).length) (v : Pat (concN C1) × Pat (concN C1))
    (hv : Reach C1 k v) : Reach C1 (k + 1) (propPat (Mf (MLs C1)[k]) v) := by
  obtain ⟨z, rfl⟩ := hv
  refine ⟨z, ?_⟩
  rw [opsB_succ C1 k hk, propPat, List.foldl_append]; rfl

lemma opsOf_split (k : ℕ) :
    opsOf (conc C1) = opsB C1 k ++ (((MLs C1).drop k).map Mf).flatten := by
  rw [opsOf_conc, opsB, ← List.flatten_append, ← List.map_append, List.take_append_drop]

lemma opsOf_split3 (k : ℕ) (hk : k < (MLs C1).length) :
    opsOf (conc C1) = opsB C1 k ++ Mf (MLs C1)[k] ++
      (((MLs C1).drop (k + 1)).map Mf).flatten := by
  rw [← opsB_succ C1 k hk, opsOf_split C1 (k + 1)]

/-- an operation of a located location's template, placed, is an operation of the macro step -/
lemma mem_Mf (G : List (Op n1 × ℕ)) (p : Op n1 × ℕ) (hp : p ∈ G) (x : OpN)
    (hx : x ∈ (ltypeOf p.1).tpl.flatten) : (x.toOp (mapOf p) : Op (concN C1)) ∈ Mf G := by
  obtain ⟨tk, htk, hxt⟩ := List.mem_flatten.mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htk
  have hj16 : j < 16 := by rw [← (ok_ops p.1).1]; exact hj
  simp only [Mf, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨_, ⟨j, hj16, rfl⟩, List.mem_flatMap.mpr ⟨p, hp, ?_⟩⟩
  simp only [tickOf, List.mem_map]
  refine ⟨x, ?_, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact hxt

/-- **Fresh qubits.** -/
theorem reach_fresh (hPF : PrepFirst (opsOf (conc C1))) (k : ℕ) (hk : k < (MLs C1).length)
    (p : Op n1 × ℕ) (hp : p ∈ (MLs C1)[k]) (f : ℕ)
    (hf : ∀ i < (ltypeOf p.1).m, f.testBit i = true → (ltypeOf p.1).fresh.testBit i = true) :
    Reach C1 k (placeP (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m (0, f))) := by
  set m := (ltypeOf p.1).m
  set v : Pat (concN C1) × Pat (concN C1) := placeP (mapOf p) m (mPP m (0, f))
  have hv1 : v.1 = 0 := by
    funext Q; simp [v, placeP, mPP]
  let A : Finset (Fin (concN C1)) :=
    (univ.filter fun i : Fin m => f.testBit i.val = true).image fun i => gat (mapOf p) i.val
  have hA : SuppIn A v := by
    constructor <;> simp only [supported, mem_filter, mem_univ, true_and] <;> intro Q hQ
    · rw [hv1]; rfl
    · simp only [v, placeP, mPP]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · have : f.testBit i.val = false := by
          by_contra hb
          exact hQ (Finset.mem_image.mpr ⟨i, by simpa using hb, h⟩)
        simp [toPat, this]
      · rfl
  -- nothing before the step touches `A`
  have hout : ∀ op ∈ opsB C1 k, ∀ Q ∈ op.qubits, Q ∉ A := by
    intro op hop Q hQ hQA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQA
    have hfi : f.testBit i.val = true := by simpa using hi
    have hfr := hf i.val i.isLt hfi
    -- the preparation of local qubit `i`
    have hok := ltypeOf_ok p.1
    simp only [LType.ok, Bool.and_eq_true] at hok
    have hfresh := hok.1.1.1.1.1.1.2
    simp only [freshOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.any_eq_true, beq_iff_eq] at hfresh
    rcases hfresh i.val i.isLt with h | ⟨x, hx, hxp⟩
    · rw [hfr] at h; exact absurd h (by decide)
    · have hmem := mem_Mf C1 _ p hp x hx
      obtain ⟨pre, post, hpp⟩ := List.append_of_mem hmem
      have hsplit := opsOf_split3 C1 k hk
      rw [hpp] at hsplit
      have hprep : (x.toOp (mapOf p) : Op (concN C1)).isPrep = true := by
        rcases hxp with rfl | rfl <;> rfl
      have hq : gat (mapOf p) i.val ∈ (x.toOp (mapOf p) : Op (concN C1)).qubits := by
        rcases hxp with rfl | rfl <;> simp [OpN.toOp, Op.qubits, gq, gat]
      exact hPF (opsB C1 k ++ pre) _ (post ++ (((MLs C1).drop (k + 1)).map Mf).flatten)
        (by rw [hsplit]; simp) hprep _ hq op (List.mem_append_left _ hop) hQ
  refine ⟨v.2, ?_⟩
  rw [show ((0 : Pat (concN C1)), v.2) = v from Prod.ext hv1.symm rfl]
  exact propPat_out _ A v hA hout

/-- **Measured qubits.** -/
theorem reach_persist (hML : MeasLast (opsOf (conc C1))) (k : ℕ) (hk : k < (MLs C1).length)
    (A : Finset (Fin (concN C1))) (v : Pat (concN C1) × Pat (concN C1)) (hA : SuppIn A v)
    (hmeas : ∀ Q ∈ A, ∃ op ∈ (Mf (MLs C1)[k] : List (Op (concN C1))), op.isMeas = true ∧
      Q ∈ op.qubits)
    (hv : Reach C1 (k + 1) v) : Reach C1 (MLs C1).length v := by
  obtain ⟨z, hz⟩ := hv
  refine ⟨z, ?_⟩
  have e : opsB C1 (MLs C1).length = opsB C1 (k + 1) ++ (((MLs C1).drop (k + 1)).map Mf).flatten := by
    rw [← opsOf_split, opsB, List.take_of_length_le le_rfl, opsOf_conc]
  rw [e, propPat, List.foldl_append]
  change propPat _ (propPat (opsB C1 (k + 1)) (0, z)) = v
  rw [hz]
  refine propPat_out _ A v hA fun op hop Q hQ hQA => ?_
  obtain ⟨o, ho, hmo, hQo⟩ := hmeas Q hQA
  obtain ⟨pre, post, hpp⟩ := List.append_of_mem ho
  have hsplit := opsOf_split3 C1 k hk
  rw [hpp] at hsplit
  exact hML (opsB C1 k ++ pre) o (post ++ (((MLs C1).drop (k + 1)).map Mf).flatten)
    (by rw [hsplit]; simp) hmo Q hQo op (List.mem_append_right _ hop) hQ

end L2

end Q

end FTQC
