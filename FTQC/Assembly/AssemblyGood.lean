/-
Stage 12, part 7: `B_good` of the run: `GoodCR` of the three outer trees with the global event
type, from `goodCR_mapE_of_num` (stage 11S) and the numeric fields `NumCR`, which are reduced
to the machine-checked shapes of the factory events (`leaf_ev_shape`, `step_ev_shape`,
`leaf_shapes`, `root_shapes`, `lower_shapes`) through `v_shape` (stage 11N).
-/
import Mathlib
import FTQC.Assembly.AssemblySkel

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset

namespace Assembly

open ConeSem FactoryInner FactoryOuter Stage3 Columns SteaneK CoverAlgebra FilterCalculus Shared
  Closure CardForms Steane

/-! ## 1. Static facts -/

lemma lsec_r1 : ∀ (s : Bool) (bl : Fin 7), lsec (r1 s bl - 26) = s := by decide
lemma lsec_r2 : ∀ (s : Bool) (bl : Fin 7), lsec (r2 s bl - 26) = s := by decide
lemma r1_range' (s : Bool) (bl : Fin 7) : 26 ≤ r1 s bl ∧ r1 s bl < 54 := by
  unfold r1; cases s <;> simp <;> omega

lemma ofFn_blocks {α : Type*} (g : Fin 7 → α) : List.ofFn g = blocks.map g := by
  simp [List.ofFn_succ, blocks]

/-- the leaf's first-round shapes are a permutation of `rawZero` / `rawPlus` -/
theorem leaf_perm (s : Bool) :
    (blocks.map fun bl => shapeL false (r1 s bl)).Perm (rawZero s) ∧
    (blocks.map fun bl => shapeL true (r1 s bl)).Perm (rawPlus s) := by
  have h := leaf_shapes
  cases s
  · rw [h.1, h.2.2.1]; decide
  · rw [h.2.1, h.2.2.2.1]; decide

/-- the leaf list of factory `b` -/
def rawOf (b : Fin 3) : Bool → List Shape := if kind2 b then rawPlus else rawZero

lemma leaf_perm' (b : Fin 3) (s : Bool) :
    (blocks.map fun bl => shapeL (kind2 b) (r1 s bl)).Perm (rawOf b s) := by
  unfold rawOf
  cases kind2 b
  · exact (leaf_perm s).1
  · exact (leaf_perm s).2

lemma leaf_last_shape (k2 s : Bool) (c : Fin 7) : shapeL k2 (r2 s c) = lastS s := by
  have h := leaf_shapes.2.2.2.2 k2 c
  cases s
  · exact h.1
  · exact h.2

/-! ## 2. The trees -/

noncomputable def lowZ : T2T :=
  .node false (np2K (tabK.measLo false) (tabK.freshLo false) false tabK.K2 4) (leaf2 rawZero) (leaf2 rawZero)
noncomputable def lowP : T2T :=
  .node true (np2K (tabK.measLo true) (tabK.freshLo true) true tabK.K2 4) (leaf2 rawPlus) (leaf2 rawPlus)

lemma zero2K_eq' : zero2K tabK = .node true (np2K (tabK.measRt true) (tabK.freshRt true) true tabK.K2 3)
    lowZ lowZ := rfl
lemma plus2K_eq' : plus2K tabK = .node false (np2K (tabK.measRt false) (tabK.freshRt false) false tabK.K2 3)
    lowP lowP := rfl

section Run

variable (adv : Finset S → S → V)

/-! ## 3. Weights of the factory events -/

theorem innerNums : InnerNums (X adv) (fun q => kindG q.1) sA := by
  refine ⟨fun a => ?_, fun a A => ?_⟩
  · show (numsN (if kindG a.1 then plusT else zeroT)).1 a.2 = ((innerN (kindG a.1)).1 a.2 : ℝ)
    cases kindG a.1
    · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_pi, Fintype.card_fin]; rfl
    · rw [if_pos rfl, plusT_eq, numsN_pi, Fintype.card_fin]; rfl
  · show (numsN (if kindG a.1 then plusT else zeroT)).2 a.2 A = ((innerN (kindG a.1)).2 a.2 A.card : ℝ)
    cases kindG a.1
    · rw [if_neg Bool.false_ne_true, zeroT_eq, numsN_mu, Fintype.card_fin]; rfl
    · rw [if_pos rfl, plusT_eq, numsN_mu, Fintype.card_fin]; rfl

lemma anc_fac (b : Fin 3) {e : OEv} (he : e ∈ oEvs (tree b) []) :
    (X adv).anc1 (.inr (b, e)) = ((ctx adv b).anc1 (tree b) e).map (lift b) := by
  show ancF adv b e = _
  unfold ancF; rw [if_pos he]

lemma loc_fac (b : Fin 3) {e : OEv} (he : e ∈ oEvs (tree b) []) :
    (X adv).Loc1 (.inr (b, e)) = (ctx adv b).Loc1 (tree b) e := by
  show LocF adv b e = _
  unfold LocF; rw [if_pos he]

theorem v_nonneg (e : Ev) : 0 ≤ (X adv).v w e := by
  show 0 ≤ coneW w ((X adv).Loc1 e) ((X adv).anc1 e) (X adv).pi1 (X adv).mu1 (X adv).t1
  exact coneW_nonneg w_nonneg _ _
    (fun a => (numsN_nonneg (tAf kindG a) (admN_treeOf (kindG a.1))).1 a.2)
    (fun a A => (numsN_nonneg (tAf kindG a) (admN_treeOf (kindG a.1))).2 a.2 A) _

theorem v_fac (b : Fin 3) {e : OEv} (he : e ∈ oEvs (tree b) []) {sh : Shape} {s : Bool}
    (hloc : ∀ i, ((ctx adv b).Loc1 (tree b) e i).card = sh.1)
    (hsec : ∀ a ∈ (ctx adv b).anc1 (tree b) e, a.2 = s)
    (hp : (((ctx adv b).anc1 (tree b) e).filter fun a => (ctx adv b).kA a.1).length = sh.2.1)
    (hz : (((ctx adv b).anc1 (tree b) e).filter fun a => !(ctx adv b).kA a.1).length = sh.2.2) :
    (X adv).v w (.inr (b, e)) = (vS sh s : ℝ) := by
  refine v_shape (k1 := fun q => kindG q.1) (sA := sA) (fun _ => rfl) rfl (innerNums adv)
    (E_nodup adv _) (fun i => by rw [loc_fac adv b he]; exact hloc i) ?_ ?_ ?_
  · intro a ha
    rw [anc_fac adv b he] at ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact hsec a' ha'
  · rw [anc_fac adv b he, List.map_map, count_map_true, List.countP_eq_length_filter]
    exact hp
  · rw [anc_fac adv b he, List.map_map, count_map_false, List.countP_eq_length_filter]
    exact hz

theorem v_leaf (b : Fin 3) {p : TPos} {pi : Bool → ℝ} {mu : Bool → Finset (Fin 7) → Finset (Fin 7) → ℝ}
    (hp : subAtG (tree b) p = some (.leaf pi mu)) {k : ℕ} (h1 : 26 ≤ k) (h2 : k < 54) :
    (X adv).v w (.inr (b, .leaf p k)) = (vS (shapeL (kind2 b) k) (lsec (k - 26)) : ℝ) := by
  have he : OEv.leaf p k ∈ oEvs (tree b) [] := oEvs_sub hp (by
    simp only [oEvs]; exact mem_leafEvs.mpr ⟨k, h1, h2, rfl⟩)
  have hS := OCtx.leaf_ev_shape (ctx_injT adv b) hp h1 h2
  have hM := leafEv_mem (kind2 := kind2 b) hp h1 h2
  refine v_fac adv b he (fun i => (hS i).1) (fun a ha => ?_) (hS 0).2.1 (hS 0).2.2
  rw [OCtx.anc1_eq] at ha
  exact (hM.2 a ha).2.1

theorem v_step (b : Fin 3) {p : TPos} {x : Bool} {np : ParamsG (Fin 7)} {l r : T2T}
    (hp : subAtG (tree b) p = some (.node x np l r)) {a : ℕ} (ha : a < np.K) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) (c : Fin 7) :
    (X adv).v w (.inr (b, .step p a j c)) = (vS (stepShape x l r j) (jsec x j) : ℝ) := by
  have he : OEv.step p a j c ∈ oEvs (tree b) [] := oEvs_sub hp (by
    simp only [oEvs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
    exact ⟨a, ha, Or.inr (mem_stepEvs.mpr ⟨j, c, hj, rfl⟩)⟩)
  have hS := OCtx.step_ev_shape (ctx_injT adv b) hp ha hj c
  have hM := stepEv_mem (kind2 := kind2 b) hp ha hj c
  refine v_fac adv b he (fun i => (hS i).1) (fun a' ha' => ?_) (hS 0).2.1 (hS 0).2.2
  rw [OCtx.anc1_eq] at ha'
  exact (hM.2 a' ha').2.2

/-! ## 4. `NumCR` -/

/-- the event weights of factory `b` -/
noncomputable abbrev vB (b : Fin 3) : OEv → ℝ := (X adv).v w ∘ fB b

theorem num_leaf (b : Fin 3) {p : TPos} (hp : subAtG (tree b) p = some (leaf2 (rawOf b))) :
    NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (leaf2 (rawOf b)) p := by
  unfold leaf2 at hp ⊢
  refine ⟨fun s => ?_, fun s A A' _ _ => ?_⟩
  · refine leaf_junkK _ (rawOf b) p s (fun e => match e with
      | .leaf _ k => shapeL (kind2 b) k | _ => (0, 0, 0)) ?_ ?_
    · show ((univ : Finset (Fin 7)).image fun bl => OEv.leaf p (r1 s bl)).val.map _ = _
      rw [Finset.image_val_of_injOn (fun bl _ bl' _ h => by
        simp only [OEv.leaf.injEq, r1] at h; exact Fin.ext (by omega)), Multiset.map_map]
      rw [Fin.univ_val_map, Multiset.coe_eq_coe, ofFn_blocks]
      exact leaf_perm' b s
    · intro e he
      obtain ⟨bl, -, rfl⟩ := Finset.mem_image.mp he
      show (X adv).v w (.inr (b, .leaf p (r1 s bl))) = _
      rw [v_leaf adv b hp (r1_range' s bl).1 (r1_range' s bl).2, lsec_r1]
  · refine leaf_muK _ p s (fun _ => rfl) (fun c => ?_) A A'
    show ∑ e ∈ ({OEv.leaf p (r2 s c)} : Finset OEv), (X adv).v w (.inr (b, e)) = _
    rw [Finset.sum_singleton, v_leaf adv b hp (r2_range s c).1 (r2_range s c).2, lsec_r2,
      leaf_last_shape]

theorem num_node (b : Fin 3) {p : TPos} {x : Bool} {m : Shape} {f : Bool → Shape} {wmin : ℕ}
    {l r : T2T} (hp : subAtG (tree b) p = some (.node x (np2K m f x tabK.K2 wmin) l r))
    (hm : stepShape x l r 3 = m) (hf : ∀ s, stepShape x l r (fe s) = f s)
    (hl : ∀ k < tabK.K2, NumCR ((ctx adv b).ocT (tree b)) (vB adv b) l ((false, k) :: p))
    (hr : ∀ k < tabK.K2, NumCR ((ctx adv b).ocT (tree b)) (vB adv b) r ((true, k) :: p)) :
    NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (.node x (np2K m f x tabK.K2 wmin) l r) p := by
  intro k hk
  have hk' : k < (np2K m f x tabK.K2 wmin).K := hk
  have hmeas : ∀ c, (vB adv b) (.step p k 3 c) = ((vS m x : ℚ) : ℝ) := fun c => by
    show (X adv).v w (.inr (b, .step p k 3 c)) = _
    rw [v_step adv b hp hk' (Or.inl rfl) c, hm]
    rfl
  have h0 : (0 : ℚ) ≤ vS m x := by
    have := v_nonneg adv (.inr (b, .step p k 3 0))
    have h := hmeas 0
    change (X adv).v w (.inr (b, .step p k 3 0)) = _ at h
    rw [h] at this
    exact_mod_cast this
  refine ⟨hl k hk, hr k hk, node_numK _ p k m f x tabK.K2 wmin (fun c => ?_) (fun s c => ?_)
    (fun e he => ?_) ?_ h0⟩
  · show ∑ e ∈ ({OEv.step p k 3 c} : Finset OEv), _ = _
    rw [Finset.sum_singleton, hmeas]
  · show ∑ e ∈ ({OEv.step p k (fe s) c} : Finset OEv), _ = _
    rw [Finset.sum_singleton]
    show (X adv).v w (.inr (b, .step p k (fe s) c)) = _
    rw [v_step adv b hp hk' (OCtx.fe_mem s) c, hf s]
    cases s <;> rfl
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp he
    exact le_of_eq (hmeas c)
  · exact Finset.card_image_le.trans (by simp)

lemma rawOf_zero (b : Fin 3) (h : kind2 b = false) : rawOf b = rawZero := by
  unfold rawOf; rw [h]; rfl
lemma rawOf_plus (b : Fin 3) (h : kind2 b = true) : rawOf b = rawPlus := by
  unfold rawOf; rw [h]; rfl

theorem num_lowZ (b : Fin 3) (hb : kind2 b = false) {p : TPos} (hp : subAtG (tree b) p = some lowZ) :
    NumCR ((ctx adv b).ocT (tree b)) (vB adv b) lowZ p := by
  unfold lowZ at hp ⊢
  have hs := (lower_shapes false (fun s => (rawSum rawZero s : ℝ)) (fun s => (rawSum rawZero s : ℝ))
    (fun s A A' => if A = ∅ then ((vS (lastS s) s : ℚ) : ℝ) ^ A'.card else 0)
    (fun s A A' => if A = ∅ then ((vS (lastS s) s : ℚ) : ℝ) ^ A'.card else 0)).1
  simp only [Prod.mk.injEq] at hs
  refine num_node adv b hp ?_ ?_ (fun k hk => ?_) (fun k hk => ?_)
  · exact hs.1
  · intro s; cases s
    · exact hs.2.1
    · exact hs.2.2
  · have h := subAtG_child hp hk false
    simp only [Bool.false_eq_true, if_false] at h
    rw [← rawOf_zero b hb] at h ⊢
    exact num_leaf adv b h
  · have h := subAtG_child hp hk true
    simp only [if_true] at h
    rw [← rawOf_zero b hb] at h ⊢
    exact num_leaf adv b h

theorem num_lowP (b : Fin 3) (hb : kind2 b = true) {p : TPos} (hp : subAtG (tree b) p = some lowP) :
    NumCR ((ctx adv b).ocT (tree b)) (vB adv b) lowP p := by
  unfold lowP at hp ⊢
  have hs := (lower_shapes false (fun s => (rawSum rawPlus s : ℝ)) (fun s => (rawSum rawPlus s : ℝ))
    (fun s A A' => if A = ∅ then ((vS (lastS s) s : ℚ) : ℝ) ^ A'.card else 0)
    (fun s A A' => if A = ∅ then ((vS (lastS s) s : ℚ) : ℝ) ^ A'.card else 0)).2
  simp only [Prod.mk.injEq] at hs
  refine num_node adv b hp ?_ ?_ (fun k hk => ?_) (fun k hk => ?_)
  · exact hs.1
  · intro s; cases s
    · exact hs.2.1
    · exact hs.2.2
  · have h := subAtG_child hp hk false
    simp only [Bool.false_eq_true, if_false] at h
    rw [← rawOf_plus b hb] at h ⊢
    exact num_leaf adv b h
  · have h := subAtG_child hp hk true
    simp only [if_true] at h
    rw [← rawOf_plus b hb] at h ⊢
    exact num_leaf adv b h

theorem num_tree (b : Fin 3) : NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (tree b) [] := by
  cases hb : kind2 b
  · have ht : tree b = zero2K tabK := by unfold tree; rw [hb]; rfl
    rw [show NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (tree b) [] =
      NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (zero2K tabK) [] from
      congrArg (fun t => NumCR ((ctx adv b).ocT (tree b)) (vB adv b) t []) ht]
    rw [zero2K_eq']
    have hroot : subAtG (tree b) [] = some (.node true (np2K (tabK.measRt true) (tabK.freshRt true) true tabK.K2 3) lowZ lowZ) := by
      rw [ht]; rfl
    have hs := (root_shapes true false false
      (np2K (tabK.measRt true) (tabK.freshRt true) true tabK.K2 3)
      (np2K (tabK.measLo false) (tabK.freshLo false) false tabK.K2 4)
      (np2K (tabK.measLo false) (tabK.freshLo false) false tabK.K2 4)
      (leaf2 rawZero) (leaf2 rawZero) (leaf2 rawZero) (leaf2 rawZero)).2
    simp only [Prod.mk.injEq] at hs
    refine num_node adv b hroot ?_ ?_ (fun k hk => ?_) (fun k hk => ?_)
    · exact hs.1.trans rfl
    · intro s; cases s
      · exact hs.2.1.trans rfl
      · exact hs.2.2.trans rfl
    · have h := subAtG_child hroot hk false
      simp only [Bool.false_eq_true, if_false] at h
      exact num_lowZ adv b hb h
    · have h := subAtG_child hroot hk true
      simp only [if_true] at h
      exact num_lowZ adv b hb h
  · have ht : tree b = plus2K tabK := by unfold tree; rw [hb]; rfl
    rw [show NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (tree b) [] =
      NumCR ((ctx adv b).ocT (tree b)) (vB adv b) (plus2K tabK) [] from
      congrArg (fun t => NumCR ((ctx adv b).ocT (tree b)) (vB adv b) t []) ht]
    rw [plus2K_eq']
    have hroot : subAtG (tree b) [] = some (.node false (np2K (tabK.measRt false) (tabK.freshRt false) false tabK.K2 3) lowP lowP) := by
      rw [ht]; rfl
    have hs := (root_shapes false true true
      (np2K (tabK.measRt false) (tabK.freshRt false) false tabK.K2 3)
      (np2K (tabK.measLo true) (tabK.freshLo true) true tabK.K2 4)
      (np2K (tabK.measLo true) (tabK.freshLo true) true tabK.K2 4)
      (leaf2 rawPlus) (leaf2 rawPlus) (leaf2 rawPlus) (leaf2 rawPlus)).1
    simp only [Prod.mk.injEq] at hs
    refine num_node adv b hroot ?_ ?_ (fun k hk => ?_) (fun k hk => ?_)
    · exact hs.1.trans rfl
    · intro s; cases s
      · exact hs.2.1.trans rfl
      · exact hs.2.2.trans rfl
    · have h := subAtG_child hroot hk false
      simp only [Bool.false_eq_true, if_false] at h
      exact num_lowP adv b hb h
    · have h := subAtG_child hroot hk true
      simp only [if_true] at h
      exact num_lowP adv b hb h

/-! ## 5. `B_good` -/

lemma reg_fac (b : Fin 3) {e : OEv} (he : e ∈ oEvs (tree b) []) :
    (X adv).RegE (fB b e) = (ctx adv b).regO (tree b) e := by
  show univ.biUnion ((X adv).Loc1 (.inr (b, e))) ∪
    ((X adv).anc1 (.inr (b, e))).toFinset.biUnion (X adv).R1 = _
  rw [loc_fac adv b he, anc_fac adv b he]
  unfold OCtx.regO
  congr 1
  ext y
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ⟨a', ha', rfl⟩, hy⟩; exact ⟨a', ha', hy⟩
  · rintro ⟨a', ha', hy⟩; exact ⟨_, ⟨a', ha', rfl⟩, hy⟩

theorem B_good : ∀ q, GoodCR ((oc adv) q) (X adv).ev1 (X adv).RegE ((X adv).v w) (tB q) [] := by
  intro q
  exact OCtx.goodCR_mapE_of_num (ctx_injT adv (tb q.1)) (ok2 (tb q.1)) (fB (tb q.1))
    (evO_sub adv (tb q.1)) (fun e he => reg_fac adv (tb q.1) he) (num_tree adv (tb q.1))

end Run

end Assembly

#print axioms Assembly.B_good

end FTQC
