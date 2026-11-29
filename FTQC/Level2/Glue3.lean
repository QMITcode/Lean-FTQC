/-
# Level 2: the start frame of a location

* `ticks_take`: the operations of the first `16 k` ticks of `conc C1` are those of the first `k`
  macro steps.
* `fresh_zero`: at the start of its macro step, a location's fresh local qubits (prepared inside
  the template) carry a zero corrected frame.
* `coverOK`: every local qubit of a type is fresh or in an input block (kernel).
-/
import FTQC.Level2.Glue2

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma take_flatMap16 {α β : Type*} (l : List α) (f : α → List β) (hf : ∀ x, (f x).length = 16)
    (k : ℕ) : (l.flatMap f).take (16 * k) = (l.take k).flatMap f := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons,
        show 16 * (k + 1) = (f x).length + 16 * k by rw [hf]; ring, List.take_append,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left, ih]

theorem ticks_take (k : ℕ) : ((conc C1).ticks.take (16 * k)).flatten = opsB C1 k := by
  have hf : ∀ insts : List Inst, (macroTicks (N := concN C1) insts).length = 16 := by
    intro insts; simp [macroTicks]
  simp only [conc]
  rw [take_flatMap16 _ _ hf, macroInsts_eq, ← List.map_take, flatten_flatMap', List.map_map, opsB]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  exact macroTicks_eq G

/-- **Fresh local qubits are zero at the start of the macro step.** -/
theorem fresh_zero (F : L2Facts C1) (σ : ℕ → Pat (concN C1) × Pat (concN C1))
    (hσ : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (i : ℕ) (hi : i < (ltypeOf p.1).m)
    (hfr : (ltypeOf p.1).fresh.testBit i = true) :
    (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)).1 (gat (mapOf p) i) = 0 ∧
    (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)).2 (gat (mapOf p) i) = 0 := by
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  set Q : Fin (concN C1) := gat (mapOf p) i
  -- the preparation of `Q` in the template
  have hok := ltypeOf_ok p.1
  simp only [LType.ok, Bool.and_eq_true] at hok
  have hfresh := hok.1.1.1.1.1.1.2
  simp only [freshOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.any_eq_true, beq_iff_eq] at hfresh
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ (ltypeOf p.1).tpl.flatten, x = .pZ i ∨ x = .pX i := by
    rcases hfresh i hi with h | h
    · rw [hfr] at h; exact absurd h (by decide)
    · exact h
  have hmem := mem_Mf C1 _ p hp x hx
  have hprep : (x.toOp (mapOf p) : Op (concN C1)).isPrep = true := by
    rcases hxp with rfl | rfl <;> rfl
  have hqx : Q ∈ (x.toOp (mapOf p) : Op (concN C1)).qubits := by
    rcases hxp with rfl | rfl <;> simp [OpN.toOp, Op.qubits, gq, gat, Q]
  -- no operation before the macro step touches `Q`
  have hbefore : ∀ op ∈ opsB C1 t, Q ∉ op.qubits := by
    intro op hop hq
    obtain ⟨pre, post, hpp⟩ := List.append_of_mem hmem
    have hsplit := opsOf_split3 C1 t hkM
    rw [hpp] at hsplit
    exact F.hPF (opsB C1 t ++ pre) _ (post ++ (((MLs C1).drop (t + 1)).map Mf).flatten)
      (by rw [hsplit]; simp) hprep Q hqx op (List.mem_append_left _ hop) hq
  have hnp : Q ∉ (conc C1).preppedBefore (16 * t) := by
    intro hq
    unfold Circuit.preppedBefore at hq
    rw [ticks_take] at hq
    obtain ⟨op, hop, hqo⟩ := List.mem_flatMap.mp hq
    exact hbefore op (List.mem_filter.mp hop).1 hqo
  exact unprep_zero (conc C1) F.hV2 (gsteps C1) σ hσ (gsteps_target_length C1) Q (16 * t) hnp
    (fun s hs hst hmem' => hnp (preppedBefore_mono _ hst _
      (targetsOK_sound _ _ F.htg s hs _ hmem' (Fin.isLt Q)))) (16 * t) le_rfl

/-- every local qubit of a type is fresh or in an input block -/
def coverOK (L : LType) : Bool :=
  (List.range L.m).all fun i => L.fresh.testBit i || L.inb.any fun o => decide (o ≤ i ∧ i < o + 7)

theorem coverOK_types (o : Op n1) : coverOK (ltypeOf o) = true := by
  cases o
  · exact (by decide : coverOK LT_pz = true)
  · exact (by decide : coverOK LT_px = true)
  · exact (by decide : coverOK LT_cx = true)
  · exact (by decide : coverOK LT_id = true)
  · exact (by decide : coverOK LT_mz = true)
  · exact (by decide : coverOK LT_mx = true)

end L2

end Q

end FTQC
