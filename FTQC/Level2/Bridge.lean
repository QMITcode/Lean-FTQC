/-
# Level 2: from the global corrected frame to a local circuit

A local circuit on `m` qubits is placed in the global one by a list `mp` (local qubit `i` is
global qubit `mp[i]`). `pullP mp` reads a global pattern pair on the image.

* `relabel_fwd`: an operation placed by an injective map acts on the pulled pattern as the local
  operation.
* `bridge`: if, over the ticks `a, …, a + b - 1`, the global operations inside the image are the
  placed local operations, the others avoid the image, the correction steps whose target meets
  the image are the placed local steps, and the others avoid it, then the pulled corrected frame
  follows the local corrected frame started from the pulled frame at tick `a`.
-/
import FTQC.Level2.Chain

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

/-- the corrected frame started from `v0` -/
def KprocFrom {m : ℕ} (C : Circuit m) (gs : List GStep) (ins : ℕ → Pat m × Pat m)
    (v0 : Pat m × Pat m) : ℕ → Pat m × Pat m
  | 0 => v0
  | t + 1 =>
    let K' := propPat (tickOps C t) (KprocFrom C gs ins v0 t) + ins t
    K' + corrAt gs t K'

/-- the global qubit of local qubit `i` -/
def gat (mp : List ℕ) (i : ℕ) : Fin N := Fin.ofNat N (mp.getD i 0)

/-- pull a global pattern pair back to the local qubits -/
def pullP (mp : List ℕ) (m : ℕ) (v : Pat N × Pat N) : Pat m × Pat m :=
  (fun i => v.1 (gat mp i.val), fun i => v.2 (gat mp i.val))

/-- place a local operation -/
def placeOp {m : ℕ} (mp : List ℕ) : Op m → Op N
  | .prepZ q => .prepZ (gat mp q.val)
  | .prepX q => .prepX (gat mp q.val)
  | .cx c t => .cx (gat mp c.val) (gat mp t.val)
  | .idle q => .idle (gat mp q.val)
  | .measZ q => .measZ (gat mp q.val)
  | .measX q => .measX (gat mp q.val)

/-- the map is injective on the local qubits -/
def InjOn (mp : List ℕ) (m : ℕ) : Prop :=
  ∀ i j : Fin m, (gat mp i.val : Fin N) = gat mp j.val → i = j

lemma pull_update {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (x : Pat N) (q : Fin m)
    (v : ZMod 2) :
    (fun i : Fin m => Function.update x (gat mp q.val) v (gat mp i.val)) =
      Function.update (fun i : Fin m => x (gat mp i.val)) q v := by
  funext i
  by_cases h : i = q
  · subst h; simp
  · have : (gat mp i.val : Fin N) ≠ gat mp q.val := fun h' => h (hinj i q h')
    simp [Function.update_of_ne this, Function.update_of_ne h]

lemma pull_single {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (q : Fin m) :
    (fun i : Fin m => (single (gat mp q.val) : Pat N) (gat mp i.val)) = single q := by
  funext i
  by_cases h : i = q
  · subst h; simp [single]
  · have : (gat mp i.val : Fin N) ≠ gat mp q.val := fun h' => h (hinj i q h')
    simp [single, Pi.single_apply, this, h]

theorem relabel_fwd {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (op : Op m)
    (v : Pat N × Pat N) : pullP mp m ((placeOp mp op).fwd v) = op.fwd (pullP mp m v) := by
  cases op with
  | cx c t =>
    simp only [pullP, placeOp, Op.fwd, Op.fx, Op.fz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Prod.ext ?_ ?_ <;> funext i
    · have := congrFun (pull_single mp hinj t) i
      simp only at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    · have := congrFun (pull_single mp hinj c) i
      simp only at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
  | prepX q =>
    simp only [pullP, placeOp, Op.fwd, Op.fx, Op.fz]
    exact Prod.ext (pull_update mp hinj _ q _) (pull_update mp hinj _ q _)
  | measX q =>
    simp only [pullP, placeOp, Op.fwd, Op.fx, Op.fz]
    exact Prod.ext (pull_update mp hinj _ q _) (pull_update mp hinj _ q _)
  | prepZ q => rfl
  | idle q => rfl
  | measZ q => rfl

lemma relabel_propPat {m : ℕ} (mp : List ℕ) (hinj : InjOn (N := N) mp m) (ops : List (Op m))
    (v : Pat N × Pat N) :
    pullP mp m (propPat (ops.map (placeOp mp)) v) = propPat ops (pullP mp m v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, propPat_cons]; rw [ih, relabel_fwd mp hinj]

/-- the image of the map, as a finite set -/
def img (mp : List ℕ) (m : ℕ) : Finset (Fin N) := (Finset.univ : Finset (Fin m)).image fun i => gat mp i.val

lemma pull_restrict {m : ℕ} (mp : List ℕ) (v : Pat N × Pat N) :
    pullP mp m (restrictP (img mp m) v) = pullP mp m v := by
  simp only [pullP, restrictP, proj]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [img]

/-! ## Correction steps -/

/-- place a local step (keys and target are local qubits) at tick offset `a` -/
def placeStep (mp : List ℕ) (a : ℕ) (s : GStep) : GStep :=
  { tick := s.tick + a, keys := s.keys.map (·.map fun i => mp.getD i 0), table := s.table,
    target := s.target.map fun i => mp.getD i 0, zsec := s.zsec }

/-- the map is injective on the local qubits and lands in range -/
def GoodMap (mp : List ℕ) (m : ℕ) : Prop :=
  m ≤ mp.length ∧ mp.Nodup ∧ ∀ i < m, mp.getD i 0 < N

lemma gat_val (mp : List ℕ) (m : ℕ) (hg : GoodMap (N := N) mp m) (i : ℕ) (hi : i < m) :
    (gat mp i : Fin N).val = mp.getD i 0 := by
  simp only [gat, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (hg.2.2 i hi)

lemma goodMap_inj (mp : List ℕ) (m : ℕ) (hg : GoodMap (N := N) mp m) : InjOn (N := N) mp m := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [gat_val mp m hg i i.isLt, gat_val mp m hg j j.isLt] at h'
  have hi : i.val < mp.length := lt_of_lt_of_le i.isLt hg.1
  have hj : j.val < mp.length := lt_of_lt_of_le j.isLt hg.1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h'
  exact Fin.ext ((List.Nodup.getElem_inj_iff hg.2.1).mp h')

lemma dot_place (mp : List ℕ) (m : ℕ) [NeZero m] (hg : GoodMap (N := N) mp m) (w : List ℕ)
    (hw : w.Nodup) (hwm : ∀ i ∈ w, i < m) (x : Pat N) :
    dot (rowP (w.map fun i => mp.getD i 0)) x = dot (rowP w) (fun i : Fin m => x (gat mp i.val)) := by
  have hnd : (w.map fun i => mp.getD i 0).Nodup := by
    refine hw.map_on fun i hi j hj h => ?_
    have := goodMap_inj mp m hg ⟨i, hwm i hi⟩ ⟨j, hwm j hj⟩ (Fin.ext (by
      rw [gat_val mp m hg i (hwm i hi), gat_val mp m hg j (hwm j hj)]; exact h))
    simpa using this
  rw [dot_rowP _ hnd (fun k hk => by
      simp only [List.mem_map] at hk; obtain ⟨i, hi, rfl⟩ := hk; exact hg.2.2 i (hwm i hi)),
    dot_rowP (N := m) w hw hwm]
  · simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, gat]
    congr 1
    exact Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (hwm i hi)])

/-- a local step's rows and target are within the local qubits, without repetition -/
def StepOK (m : ℕ) (s : GStep) : Prop :=
  (∀ w ∈ s.keys, w.Nodup ∧ ∀ i ∈ w, i < m) ∧ s.target.length = 7 ∧ ∀ i ∈ s.target, i < m

lemma keyN_place (mp : List ℕ) (m : ℕ) [NeZero m] (hg : GoodMap (N := N) mp m) (a : ℕ) (s : GStep)
    (hs : StepOK m s) (x : Pat N) :
    keyN (placeStep mp a s) x = keyN s (fun i : Fin m => x (gat mp i.val)) := by
  unfold keyN placeStep
  simp only
  obtain ⟨hk, _, _⟩ := hs
  generalize s.keys = l at hk ⊢
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, List.foldr_cons, List.foldr_cons,
      dot_place mp m hg w (hk w (by simp)).1 (hk w (by simp)).2 x,
      ih (fun w' hw' => hk w' (by simp [hw']))]

lemma getD_inj (mp : List ℕ) (m : ℕ) (hg : GoodMap (N := N) mp m) (a b : ℕ) (ha : a < m)
    (hb : b < m) (h : mp.getD a 0 = mp.getD b 0) : a = b := by
  have ha' : a < mp.length := lt_of_lt_of_le ha hg.1
  have hb' : b < mp.length := lt_of_lt_of_le hb hg.1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb',
    Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff hg.2.1).mp h

lemma blockPat_place (mp : List ℕ) (m : ℕ) (hg : GoodMap (N := N) mp m) (target : List ℕ)
    (hlen : target.length = 7) (ht : ∀ i ∈ target, i < m) (msk : ℕ) :
    (fun i : Fin m => (blockPat (target.map fun i => mp.getD i 0) msk : Pat N) (gat mp i.val)) =
      blockPat target msk := by
  funext i
  unfold blockPat
  have key : ∀ k < 7, ((target.map fun i => mp.getD i 0).getD k 0 == (gat mp i.val : Fin N).val) =
      (target.getD k 0 == i.val) := by
    intro k hk
    have hk' : k < target.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD (l := target),
      List.getElem?_eq_getElem hk', Option.getD_some, gat_val mp m hg i.val i.isLt]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · exact getD_inj mp m hg _ _ (ht _ (List.getElem_mem hk')) i.isLt
    · intro h; rw [h]
  have hany : ((List.range 7).any fun k => msk.testBit k &&
      ((target.map fun i => mp.getD i 0).getD k 0 == (gat mp i.val : Fin N).val)) =
      ((List.range 7).any fun k => msk.testBit k && (target.getD k 0 == i.val)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨k, hk, hb, he⟩; exact ⟨k, hk, hb, (key k hk) ▸ he⟩
    · rintro ⟨k, hk, hb, he⟩; exact ⟨k, hk, hb, (key k hk).symm ▸ he⟩
  rw [hany]

lemma corrPat_place (mp : List ℕ) (m : ℕ) [NeZero m] (hg : GoodMap (N := N) mp m) (a : ℕ)
    (s : GStep) (hs : StepOK m s) (x : Pat N) :
    pullP mp m (corrPat (placeStep mp a s) (keyN (placeStep mp a s) x) : Pat N × Pat N) =
      (corrPat s (keyN s (fun i : Fin m => x (gat mp i.val))) : Pat m × Pat m) := by
  rw [keyN_place mp m hg a s hs x]
  unfold corrPat pullP placeStep
  simp only
  have hb := blockPat_place mp m hg s.target hs.2.1 hs.2.2
    (lookupT (keyN s fun i : Fin m => x (gat mp i.val)) s.table)
  split_ifs
  · refine Prod.ext ?_ ?_
    · rfl
    · exact hb
  · refine Prod.ext ?_ ?_
    · exact hb
    · rfl

/-! ## The bridge -/

/-- a step's target meets the image -/
def meets (mp : List ℕ) (m : ℕ) (s : GStep) : Bool := s.target.any fun q => (mp.take m).contains q

lemma pullP_add {m : ℕ} (mp : List ℕ) (u v : Pat N × Pat N) :
    pullP mp m (u + v) = pullP mp m u + pullP mp m v := rfl

lemma pullP_zero {m : ℕ} (mp : List ℕ) : pullP mp m (0 : Pat N × Pat N) = 0 := rfl

lemma pullP_sum {m : ℕ} (mp : List ℕ) (l : List (Pat N × Pat N)) :
    pullP mp m l.sum = (l.map (pullP mp m)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons, List.map_cons, pullP_add, ih]

lemma list_sum_split {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun a => !p a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [List.filter_cons, h, ih] <;> abel

lemma pull_corr_out (mp : List ℕ) (m : ℕ) (hg : GoodMap (N := N) mp m) (s : GStep)
    (htl : s.target.length = 7) (hs : meets mp m s = false) (key : ℕ) :
    pullP mp m (corrPat s key : Pat N × Pat N) = 0 := by
  have hb : (fun i : Fin m => (blockPat s.target (lookupT key s.table) : Pat N) (gat mp i.val)) = 0 := by
    funext i
    simp only [blockPat, Pi.zero_apply]
    rw [if_neg]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
    intro k hk _ he
    have hmem : s.target.getD k 0 ∈ s.target := by
      have hk' : k < s.target.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; exact List.getElem_mem hk'
    rw [gat_val mp m hg i.val i.isLt] at he
    have hi : mp.getD i.val 0 ∈ mp.take m := by
      have hl : i.val < mp.length := lt_of_lt_of_le i.isLt hg.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.mem_take_iff_getElem.mpr ⟨i.val, by simp; omega, rfl⟩
    have : meets mp m s = true := by
      unfold meets; rw [List.any_eq_true]
      exact ⟨_, hmem, by rw [he]; exact List.elem_iff.mpr hi⟩
    rw [hs] at this; exact Bool.noConfusion this
  unfold corrPat
  split_ifs
  · simp only [pullP]; exact Prod.ext rfl hb
  · simp only [pullP]; exact Prod.ext hb rfl

/-- **The bridge.** -/
theorem bridge {m : ℕ} [NeZero m] (C : Circuit N) (gs : List GStep) (ins : ℕ → Pat N × Pat N)
    (Cl : Circuit m) (ls : List GStep) (mp : List ℕ) (hg : GoodMap (N := N) mp m)
    (hls : ∀ s ∈ ls, StepOK m s) (hgt : ∀ s ∈ gs, s.target.length = 7) (a b : ℕ)
    (hB1 : ∀ j < b, ∀ op ∈ tickOps C (a + j), op.Inside (img mp m) ∨ op.Outside (img mp m))
    (hB2 : ∀ j < b, insideOps (img mp m) (tickOps C (a + j)) = (tickOps Cl j).map (placeOp mp))
    (hB3 : ∀ j < b, ((gs.filter fun s => s.tick == a + j).filter (meets mp m)) =
      (ls.filter fun s => s.tick == j).map (placeStep mp a)) :
    ∀ j ≤ b, pullP mp m (Kproc C gs ins (a + j)) =
      KprocFrom Cl ls (fun j => pullP mp m (ins (a + j))) (pullP mp m (Kproc C gs ins a)) j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjb : j < b := by omega
    have e1 : Kproc C gs ins (a + (j + 1)) =
        (propPat (tickOps C (a + j)) (Kproc C gs ins (a + j)) + ins (a + j)) +
          corrAt gs (a + j) (propPat (tickOps C (a + j)) (Kproc C gs ins (a + j)) + ins (a + j)) := by
      rw [show a + (j + 1) = (a + j) + 1 by omega]; rfl
    rw [e1]
    simp only [KprocFrom]
    rw [← ih (by omega)]
    -- the push
    have hpush : ∀ x : Pat N × Pat N, pullP mp m (propPat (tickOps C (a + j)) x) =
        propPat (tickOps Cl j) (pullP mp m x) := by
      intro x
      rw [← pull_restrict mp (propPat _ x), propPat_restrict _ _ (hB1 j hjb) x, pull_restrict,
        hB2 j hjb, relabel_propPat mp (goodMap_inj mp m hg), pull_restrict]
    set K' := propPat (tickOps C (a + j)) (Kproc C gs ins (a + j)) + ins (a + j)
    have hK' : pullP mp m K' = propPat (tickOps Cl j) (pullP mp m (Kproc C gs ins (a + j))) +
        pullP mp m (ins (a + j)) := by
      simp only [K', pullP_add, hpush]
    rw [pullP_add, hK']
    congr 1
    -- the corrections
    unfold corrAt
    rw [pullP_sum, List.map_map, list_sum_split _ (meets mp m)]
    have hzero : (((gs.filter fun s => s.tick == a + j).filter fun s => !meets mp m s).map
        (pullP mp m ∘ fun s => (corrPat s (keyN s K'.1) : Pat N × Pat N))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        beq_iff_eq, Function.comp] at hx
      obtain ⟨s, ⟨⟨hs, _⟩, hm⟩, rfl⟩ := hx
      exact pull_corr_out mp m hg s (hgt s hs) hm _
    rw [hzero, add_zero, hB3 j hjb, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp]
    simp only [List.mem_filter] at hs
    rw [corrPat_place mp m hg a s (hls s hs.1) K'.1, ← hK']
    rfl

end L2

end Q

end FTQC
