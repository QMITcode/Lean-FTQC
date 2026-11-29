/-
# Level 2: placing local patterns

`placeP mp m u` pushes a pattern pair on `m` local qubits forward to the global qubits along the
map `mp` (local qubit `i` is global qubit `gat mp i`).

* `pull_placeP`, `placeP_pull`: with an injective map, placing and pulling back are inverse (on
  patterns supported in the image).
* `propPat_supp`: operations each inside or outside a set keep patterns supported in it.
* `place_prop`: **locality of propagation.** If every operation of a list is inside or outside
  the image, and the inside ones are the placed local operations `Λ`, then propagating a placed
  pattern is placing the locally propagated pattern.
-/
import FTQC.Level2.LocCheck

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

/-- push a local pattern pair forward along `mp` -/
def placeP (mp : List ℕ) (m : ℕ) (u : Pat m × Pat m) : Pat N × Pat N :=
  (fun q => ∑ i : Fin m, if gat mp i.val = q then u.1 i else 0,
   fun q => ∑ i : Fin m, if gat mp i.val = q then u.2 i else 0)

lemma placeP_add (mp : List ℕ) (m : ℕ) (u v : Pat m × Pat m) :
    (placeP mp m (u + v) : Pat N × Pat N) = placeP mp m u + placeP mp m v := by
  simp only [placeP]
  refine Prod.ext ?_ ?_ <;> funext q <;>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;> split_ifs <;> simp

@[simp] lemma placeP_zero (mp : List ℕ) (m : ℕ) : (placeP mp m 0 : Pat N × Pat N) = 0 := by
  simp only [placeP]
  refine Prod.ext ?_ ?_ <;> funext q <;> simp

lemma placeP_at {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (u : Pat m × Pat m) (i : Fin m) :
    (placeP mp m u : Pat N × Pat N).1 (gat mp i.val) = u.1 i ∧
      (placeP mp m u : Pat N × Pat N).2 (gat mp i.val) = u.2 i := by
  simp only [placeP]
  constructor <;>
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg]; intro h; exact hj (hinj j i h)
    · simp

lemma placeP_out {m : ℕ} (mp : List ℕ) (u : Pat m × Pat m) (q : Fin N) (hq : q ∉ img mp m) :
    (placeP mp m u : Pat N × Pat N).1 q = 0 ∧ (placeP mp m u : Pat N × Pat N).2 q = 0 := by
  simp only [placeP]
  constructor <;>
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro h; exact hq (by rw [← h]; simp [img])

lemma pull_placeP {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (u : Pat m × Pat m) :
    pullP mp m (placeP mp m u : Pat N × Pat N) = u := by
  simp only [pullP]
  refine Prod.ext ?_ ?_ <;> funext i
  · exact (placeP_at mp hinj u i).1
  · exact (placeP_at mp hinj u i).2

lemma placeP_supp {m : ℕ} (mp : List ℕ) (u : Pat m × Pat m) :
    SuppIn (img mp m) (placeP mp m u : Pat N × Pat N) := by
  constructor <;> simp only [supported, mem_filter, mem_univ, true_and] <;> intro q hq
  · exact (placeP_out mp u q hq).1
  · exact (placeP_out mp u q hq).2

lemma placeP_pull {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (v : Pat N × Pat N)
    (hv : SuppIn (img mp m) v) : placeP mp m (pullP mp m v) = v := by
  obtain ⟨h1, h2⟩ := hv
  simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
  refine Prod.ext ?_ ?_ <;> funext q
  · by_cases hq : q ∈ img mp m
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (placeP_at mp hinj _ i).1
    · rw [(placeP_out mp _ q hq).1, h1 q hq]
  · by_cases hq : q ∈ img mp m
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (placeP_at mp hinj _ i).2
    · rw [(placeP_out mp _ q hq).2, h2 q hq]

/-! ## Support -/

lemma fwd_supp (op : Op N) (A : Finset (Fin N)) (h : op.Inside A ∨ op.Outside A)
    (v : Pat N × Pat N) (hv : SuppIn A v) : SuppIn A (op.fwd v) := by
  rcases h with hin | hout
  · obtain ⟨h1, h2⟩ := hv
    simp only [SuppIn, supported, mem_filter, mem_univ, true_and] at h1 h2 ⊢
    cases op with
    | cx c t =>
      have hc : c ∈ A := hin c (by simp [Op.qubits])
      have ht : t ∈ A := hin t (by simp [Op.qubits])
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have : i ≠ t := fun h => hi (h ▸ ht)
        simp [Op.fwd, Op.fx, h1 i hi, single, Pi.single_apply, this]
      · have : i ≠ c := fun h => hi (h ▸ hc)
        simp [Op.fwd, Op.fz, h2 i hi, single, Pi.single_apply, this]
    | prepX q =>
      have hq : q ∈ A := hin q (by simp [Op.qubits])
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
      · have : i ≠ q := fun h => hi (h ▸ hq)
        simp [Op.fwd, Op.fx, Op.fz, Function.update_of_ne this, h1 i hi, h2 i hi]
    | measX q =>
      have hq : q ∈ A := hin q (by simp [Op.qubits])
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
      · have : i ≠ q := fun h => hi (h ▸ hq)
        simp [Op.fwd, Op.fx, Op.fz, Function.update_of_ne this, h1 i hi, h2 i hi]
    | prepZ q => exact ⟨h1, h2⟩
    | idle q => exact ⟨h1, h2⟩
    | measZ q => exact ⟨h1, h2⟩
  · rw [fwd_of_supp_out op v A hv hout]; exact hv

lemma propPat_supp (ops : List (Op N)) (A : Finset (Fin N))
    (h : ∀ op ∈ ops, op.Inside A ∨ op.Outside A) (v : Pat N × Pat N) (hv : SuppIn A v) :
    SuppIn A (propPat ops v) := by
  induction ops generalizing v with
  | nil => exact hv
  | cons op ops ih =>
    rw [propPat_cons]
    exact ih (fun o ho => h o (by simp [ho])) _ (fwd_supp op A (h op (by simp)) v hv)

lemma supp_restrict (A : Finset (Fin N)) (v : Pat N × Pat N) (hv : SuppIn A v) :
    restrictP A v = v := by
  obtain ⟨h1, h2⟩ := hv
  simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
  refine Prod.ext ?_ ?_ <;> funext q <;> by_cases hq : q ∈ A
  · simp [restrictP, proj, hq]
  · simp [restrictP, proj, hq, h1 q hq]
  · simp [restrictP, proj, hq]
  · simp [restrictP, proj, hq, h2 q hq]

/-- **Locality of propagation.** -/
theorem place_prop {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (ops : List (Op N))
    (Λ : List (Op m)) (h1 : ∀ op ∈ ops, op.Inside (img mp m) ∨ op.Outside (img mp m))
    (h2 : insideOps (img mp m) ops = Λ.map (placeOp mp)) (u : Pat m × Pat m) :
    propPat ops (placeP mp m u : Pat N × Pat N) = placeP mp m (propPat Λ u) := by
  have hs := propPat_supp ops (img mp m) h1 _ (placeP_supp mp u)
  rw [← placeP_pull mp hinj _ hs]
  congr 1
  rw [← pull_restrict mp (propPat ops _), propPat_restrict _ _ h1, pull_restrict, h2,
    relabel_propPat mp hinj, supp_restrict _ _ (placeP_supp mp u), pull_placeP mp hinj]

/-- operations avoiding the support of a pattern leave it unchanged -/
lemma propPat_out (ops : List (Op N)) (A : Finset (Fin N)) (v : Pat N × Pat N) (hv : SuppIn A v)
    (h : ∀ op ∈ ops, ∀ q ∈ op.qubits, q ∉ A) : propPat ops v = v := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [propPat_cons, fwd_of_supp_out op v A hv (h op (by simp))]
    exact ih (fun o ho => h o (by simp [ho]))

end L2

end Q

end FTQC
