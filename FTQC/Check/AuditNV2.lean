/-
AUDIT (independent): faults INSIDE the factories reach the output of the assembled model.

* `nonvacuous_inner`: 4 faulty survivor-idle locations at the root (attempt 0) of the inner |0>
  trees of the ECb ancillas of op 7, columns 0, 1, coordinates 0, 1, give an X logical error of
  the output (adversary `advY`).
* `nonvacuous_outer`: 4 faulty CX locations of the survivor's inner ECb (op 5) in attempt 0 of
  the ROOT check of the outer |0>_L tree delivering Q (factory 0), columns 0, 1, coordinates
  0, 1, give an X logical error of the output (adversary `advX`, X on every side). The error is
  carried through the whole program: inner EC (op 2) turns each weight-2 column into an inner
  logical error, the outer EC (op 4) miscorrects column 2, and the final ideal decoding reads
  the outer logical X.
-/
import Mathlib
import FTQC.Check.AuditNV

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset Pattern

namespace AuditNV

open ConeSem Stage3

section Pos

open FactoryInner FactoryOuter

variable {S : Type*} [DecidableEq S]

def posI : Loc → TPos
  | .leaf p _ => p
  | .gate p _ _ => p
  | .meas p _ _ => p
  | .idle p _ _ => p

/-- the inner output at `p` is 0 if no faulty location lies in the subtree at `p` -/
theorem outT_zero_at (kind : Bool) (emb : Loc → S) (adv : Finset S → S → V) (F : Finset S) :
    ∀ (t : NTree (Fin 7)) (p : TPos), (∀ ℓ, emb ℓ ∈ F → ¬ p <:+ posI ℓ) →
      outT kind emb adv F t p = 0 := by
  intro t
  induction t with
  | leaf pi mu =>
    intro p h
    have hv : ∀ j, val emb adv F (.leaf p j) = 0 := fun j =>
      val_of_not (fun hm => h _ hm (List.suffix_refl p))
    simp only [outT, hv]
    rw [leafOut_eq]; exact effSum_zero _ _
  | node x tp l r ihl ihr =>
    intro p h
    have hc : ∀ d k, ∀ ℓ, emb ℓ ∈ F → ¬ ((d, k) :: p) <:+ posI ℓ := fun d k ℓ hm hs =>
      h ℓ hm ((List.suffix_cons _ _).trans hs)
    have hg : ∀ k c, val emb adv F (.gate p k c) = 0 := fun k c =>
      val_of_not (fun hm => h _ hm (List.suffix_refl p))
    have hi : ∀ k c, val emb adv F (.idle p k c) = 0 := fun k c =>
      val_of_not (fun hm => h _ hm (List.suffix_refl p))
    rw [outT_node, ihl _ (hc _ _), ihr _ (hc _ _)]
    funext s c
    simp [surv, hg, hi]

variable [Fintype S]

def posO : OLoc → TPos
  | .leaf p _ _ => p
  | .step p _ _ _ _ => p

/-- the outer output at `p` is 0 if no faulty outer location lies in the subtree at `p` and no
inner-ancilla location is faulty -/
theorem blk2_zero_at (X : OCtx S) (F : Finset S) (hA : ∀ r ℓ, X.embA r ℓ ∉ F) :
    ∀ (t : FactoryOuter.T2T) (p : TPos), (∀ o, X.embO o ∈ F → ¬ p <:+ posO o) →
      (X.blk2 t p).1 F = 0 := by
  have hin : ∀ q, inp1f X.kA X.embA X.adv q F = 0 := fun q => by
    unfold inp1f; rw [outT_zero _ _ _ _ (hA q.1)]; rfl
  intro t
  induction t with
  | leaf pi mu =>
    intro p h
    rw [X.blk2_leaf]
    have := run_zero (X.leafM p) F 54
      (fun k _ r c i hm => h (.leaf p (k, r) i) hm (List.suffix_refl p))
      (fun k _ c s => hin (.leaf p k, s))
      (fun k _ s c => rfl) 54 le_rfl
    funext c s i
    simp only
    rw [this]; rfl
  | node x np l r ihl ihr =>
    intro p h
    have hc : ∀ d k, ∀ o, X.embO o ∈ F → ¬ ((d, k) :: p) <:+ posO o := fun d k o hm hs =>
      h o hm ((List.suffix_cons _ _).trans hs)
    rw [X.blk2_node]
    funext c s i
    simp only
    rw [run_zero _ F 6 (fun k _ r c i hm => h (.step p _ (k, r) c i) hm (List.suffix_refl p))
      (fun k _ c s => hin _) ?_ 6 le_rfl]
    · rfl
    · intro k _ s c
      show (if (k, s).1 = 0 then (X.blk2 l _).1 F c (k, s).2 else
        if (k, s).1 = 1 then (X.blk2 r _).1 F c (k, s).2 else 0) = 0
      rw [ihl _ (hc _ _), ihr _ (hc _ _)]
      split_ifs <;> rfl

end Pos

section Run

open Assembly FactoryInner FactoryOuter

lemma small2 {c : Fin 7} (h : c.val < 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨_ | _ | _, _⟩ <;> simp_all <;> omega

/-! ### (c) inner-factory faults -/

def G1 : Finset GLoc :=
  {.pin 7 0 (.idle [] 0 0), .pin 7 0 (.idle [] 0 1), .pin 7 1 (.idle [] 0 0),
   .pin 7 1 (.idle [] 0 1)}

noncomputable def F1 : Finset S := G1.image embG

lemma idle_mem (c : Fin 7) (i : Fin 7) : GLoc.pin 7 c (.idle [] 0 i) ∈ Univ := by
  apply pin_mem_Univ
  · simp [progRds]
  · have : treeOf (kindP 7) = Steane.zeroT := by simp [treeOf, kindP]
    rw [this, Steane.zeroT]
    apply locs_step (k := 0) (by simp [Steane.tpR])
    rw [mem_stepLocs]; exact ⟨i, Or.inr (Or.inr rfl)⟩

lemma G1_univ : ∀ g ∈ G1, g ∈ Univ := by
  intro g hg
  simp only [G1, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact idle_mem _ _

lemma notF1 {g : GLoc} (h : g ∉ G1) : embG g ∉ F1 := fun h' => h (embG_mem_image G1_univ h')

lemma memF1 {c : Fin 7} {ℓ : Loc} (h : embG (.pin 7 c ℓ) ∈ F1) :
    c.val < 2 ∧ ∃ i : Fin 7, i.val < 2 ∧ ℓ = .idle [] 0 i := by
  have := embG_mem_image G1_univ h
  simp only [G1, Finset.mem_insert, Finset.mem_singleton, GLoc.pin.injEq] at this
  rcases this with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
    refine ⟨by simp, _, ?_, rfl⟩ <;> simp

lemma memF1' (c i : Fin 7) : embG (.pin 7 c (.idle [] 0 i)) ∈ F1 ↔ (c.val < 2 ∧ i.val < 2) := by
  constructor
  · intro h
    obtain ⟨hc, i', hi', he⟩ := memF1 h
    simp only [Loc.idle.injEq] at he
    exact ⟨hc, he.2.2 ▸ hi'⟩
  · rintro ⟨hc, hi⟩
    apply Finset.mem_image_of_mem
    rcases small2 hc with rfl | rfl <;> rcases small2 hi with rfl | rfl <;> simp [G1]

lemma inp1_F1_other (adv : Finset S → S → V) (q : R1 × Bool) (hq : ∀ c, q.1 ≠ .inl (7, c)) :
    (M adv).inp1 q F1 = 0 := by
  show inp1f kindG embAG adv q F1 = 0
  unfold inp1f
  rw [outT_zero _ _ _ _ ?_]
  · rfl
  intro ℓ
  rcases q with ⟨⟨k, c⟩ | r, s⟩
  · simp only [embAG]
    split_ifs
    · refine notF1 ?_
      simp only [G1, Finset.mem_insert, Finset.mem_singleton, GLoc.pin.injEq, not_or]
      have : k ≠ 7 := fun h => hq c (by simp [h])
      exact ⟨fun h => this h.1, fun h => this h.1, fun h => this h.1, fun h => this h.1⟩
    · exact notF1 (by simp [G1])
  · simp only [embAG]
    split_ifs
    · exact notF1 (by simp [G1])
    · exact notF1 (by simp [G1])

lemma inp2_F1 (adv : Finset S → S → V) (q : ℕ × Bool) (c : Fin 7) : (M adv).inp2 q c F1 = 0 := by
  show ((ctx adv (tb q.1)).blk2 (tree (tb q.1)) []).1 F1 c q.2 = 0
  rw [blk2_zero (ctx adv (tb q.1)) F1 ?_ ?_]
  · rfl
  · intro o; exact notF1 (by simp [G1])
  · intro r ℓ
    show (if r ∈ oRds (tree (tb q.1)) [] then embG (.fac (tb q.1) (.inr (r, ℓ))) else embG (.dum ℓ)) ∉ F1
    split_ifs
    · exact notF1 (by simp [G1])
    · exact notF1 (by simp [G1])

/-- the X pattern delivered by the inner |0> tree of reading `(7, c)` under `F1` -/
lemma inp1_F1_seven (c : Fin 7) : (M advY).inp1 (.inl (7, c), false) F1 = v4 c := by
  show outT (kindG (.inl (7, c))) (embAG (.inl (7, c))) advY F1 (treeOf (kindG (.inl (7, c)))) [] false = v4 c
  have hk : kindG (.inl (7, c)) = false := by simp [kindG, kindP]
  have he : embAG (.inl (7, c)) = fun ℓ => embG (.pin 7 c ℓ) := by
    funext ℓ; simp [embAG, progRds]
  rw [hk, he]
  have ht : treeOf false = Steane.zeroT := by simp [treeOf]
  rw [ht, Steane.zeroT, outT_node]
  -- the children are clean
  have hch : ∀ (t : NTree (Fin 7)) d k,
      outT false (fun ℓ => embG (.pin 7 c ℓ)) advY F1 t ((d, k) :: []) = 0 := by
    intro t d k
    apply outT_zero_at
    intro ℓ hm hs
    obtain ⟨-, i, -, rfl⟩ := memF1 hm
    simp [posI] at hs
  have hg : ∀ k c', val (fun ℓ => embG (.pin 7 c ℓ)) advY F1 (.gate [] k c') = 0 := fun k c' =>
    val_of_not (fun hm => by obtain ⟨-, i, -, h⟩ := memF1 hm; cases h)
  have hm' : ∀ k c', val (fun ℓ => embG (.pin 7 c ℓ)) advY F1 (.meas [] k c') = 0 := fun k c' =>
    val_of_not (fun hm => by obtain ⟨-, i, -, h⟩ := memF1 hm; cases h)
  have h0 : firstAcc (accAt false (fun ℓ => embG (.pin 7 c ℓ)) advY F1 true
      (.node false (Steane.tpR 4) Steane.leafZ Steane.leafZ)
      (.node false (Steane.tpR 4) Steane.leafZ Steane.leafZ) []) (Steane.tpR 3).K = 0 := by
    apply firstAcc_eq (by simp [Steane.tpR])
    · unfold accAt
      rw [hch, hch]
      have : mpat true 0 0 (fun c' => val (fun ℓ => embG (.pin 7 c ℓ)) advY F1 (.gate [] 0 c'))
          (fun c' => val (fun ℓ => embG (.pin 7 c ℓ)) advY F1 (.meas [] 0 c')) = 0 := by
        funext c'; simp [mpat, hg, hm']
      rw [this]; exact (triv _ _).zero_mem
    · intro j hj; omega
  rw [h0, hch, hch]
  funext i
  simp only [surv, hg, Bool.false_eq_true, if_false, Pi.zero_apply, zero_add]
  simp only [FactoryInner.val]
  by_cases h : c.val < 2 ∧ i.val < 2
  · rw [if_pos ((memF1' c i).mpr h)]; simp [advY, v4, h]
  · rw [if_neg (fun h' => h ((memF1' c i).mp h'))]; simp only [v4, if_neg h]; rfl

/-- **(c)**: faults only at the root survivor idles of the inner ancilla trees of op 7 cause an
X logical error of the output -/
theorem nonvacuous_inner :
    ((M advY).code2 false).lbit ((M advY).ye F1 8) ≠ 0 := by
  have h7 := run_zero (M advY) F1 7
    (fun k hk r c i => notF1 (by simp [G1]))
    (fun k hk c s => inp1_F1_other advY _ (fun c' h => by
      change Sum.inl (k, c) = Sum.inl (7, c') at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h; omega))
    (fun k _ s c => inp2_F1 advY _ c) 7 le_rfl
  have hp7 : (M advY).prog[7]? = some (.ec true ()) := rfl
  have h8 : (M advY).run F1 8 () false = v4 := by
    rw [(M advY).run_some hp7, h7]
    funext c i
    have hf : (M advY).flt F1 (7, false) false false c = 0 :=
      flt_zero _ (fun c i => notF1 (by simp [G1])) _ _ _
    simp only [Model.step, if_true, Bool.false_eq_true, if_false, Pi.zero_apply, zero_add, hf,
      add_zero]
    show (M advY).inp1 (.inl (7, c), false) F1 i = v4 c i
    rw [inp1_F1_seven]
  have hy : (M advY).ye F1 8 = fun c => Steane.code.lbit (v4 c) := by
    funext c
    show ((M advY).code false).lbit ((M advY).run F1 8 () false c) = _
    rw [h8]; rfl
  rw [hy]
  exact final_calc

/-! ### (d) outer-factory faults -/

/-- the adversary inserting `X` on every side -/
def advX : Finset S → S → V := fun _ _ _ s => if s then 0 else 1

/-- the survivor's ECb CX (class `(5, false)`) of attempt 0 of the root check of factory 0 -/
def G2 : Finset GLoc :=
  {.fac 0 (.inl (.step [] 0 (5, false) 0 0)), .fac 0 (.inl (.step [] 0 (5, false) 0 1)),
   .fac 0 (.inl (.step [] 0 (5, false) 1 0)), .fac 0 (.inl (.step [] 0 (5, false) 1 1))}

noncomputable def F2 : Finset S := G2.image embG

lemma tree0 : tree 0 = SteaneK.zero2K SteaneK.tabK := by simp [tree, kind2]

lemma step_mem (c i : Fin 7) : GLoc.fac 0 (.inl (.step [] 0 (5, false) c i)) ∈ Univ := by
  apply fac_mem_Univ
  unfold TLs
  apply Finset.mem_union_left
  apply Finset.mem_image_of_mem
  rw [tree0, SteaneK.zero2K]
  simp only [oLocs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  refine ⟨0, by simp [SteaneK.np2K, SteaneK.tabK], Or.inr ?_⟩
  rw [mem_stepOLocs]
  exact ⟨(5, false), c, i, by simp [stepCls], rfl⟩

lemma G2_univ : ∀ g ∈ G2, g ∈ Univ := by
  intro g hg
  simp only [G2, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact step_mem _ _

lemma notF2 {g : GLoc} (h : g ∉ G2) : embG g ∉ F2 := fun h' => h (embG_mem_image G2_univ h')

lemma memF2 {b : Fin 3} {o : OLoc} (h : embG (.fac b (.inl o)) ∈ F2) :
    b = 0 ∧ ∃ c i : Fin 7, c.val < 2 ∧ i.val < 2 ∧ o = .step [] 0 (5, false) c i := by
  have := embG_mem_image G2_univ h
  simp only [G2, Finset.mem_insert, Finset.mem_singleton, GLoc.fac.injEq, Sum.inl.injEq] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨rfl, _, _, by simp, by simp, rfl⟩

lemma memF2' (c i : Fin 7) : embG (.fac 0 (.inl (.step [] 0 (5, false) c i))) ∈ F2 ↔
    (c.val < 2 ∧ i.val < 2) := by
  constructor
  · intro h
    obtain ⟨-, c', i', hc, hi, he⟩ := memF2 h
    simp only [OLoc.step.injEq] at he
    obtain ⟨-, -, -, rfl, rfl⟩ := he
    exact ⟨hc, hi⟩
  · rintro ⟨hc, hi⟩
    apply Finset.mem_image_of_mem
    rcases small2 hc with rfl | rfl <;> rcases small2 hi with rfl | rfl <;> simp [G2]

lemma embA_notF2 (adv : Finset S → S → V) (b : Fin 3) (r : ORd) (ℓ : Loc) :
    (ctx adv b).embA r ℓ ∉ F2 := by
  show (if r ∈ oRds (tree b) [] then embG (.fac b (.inr (r, ℓ))) else embG (.dum ℓ)) ∉ F2
  split_ifs
  · exact notF2 (by simp [G2])
  · exact notF2 (by simp [G2])

lemma inp1_F2 (adv : Finset S → S → V) (q : R1 × Bool) : (M adv).inp1 q F2 = 0 := by
  show inp1f kindG embAG adv q F2 = 0
  unfold inp1f
  rw [outT_zero _ _ _ _ ?_]
  · rfl
  intro ℓ
  rcases q with ⟨r | r, s⟩
  · simp only [embAG]
    split_ifs
    · exact notF2 (by simp [G2])
    · exact notF2 (by simp [G2])
  · simp only [embAG]
    split_ifs
    · exact notF2 (by simp [G2])
    · exact notF2 (by simp [G2])

lemma inp2_F2_other (adv : Finset S → S → V) (k : ℕ) (hk : k = 4 ∨ k = 5) (s : Bool) (c : Fin 7) :
    (M adv).inp2 (k, s) c F2 = 0 := by
  show ((ctx adv (tb k)).blk2 (tree (tb k)) []).1 F2 c s = 0
  have hb : tb k ≠ 0 := by rcases hk with rfl | rfl <;> decide
  rw [blk2_zero (ctx adv (tb k)) F2 ?_ (embA_notF2 adv _)]
  · rfl
  · intro o h
    exact hb (memF2 h).1

/-- the X pattern delivered by a root check of sector Z of factory 0 under `F2` (any subtrees) -/
lemma blk2_root_F2 (np : Shared.ParamsG (Fin 7)) (hK : 0 < np.K) (l r : T2T) (c : Fin 7) :
    ((ctx advX 0).blk2 (.node true np l r) []).1 F2 c false = v4 c := by
  set X0 := ctx advX 0 with hX0
  rw [X0.blk2_node]
  simp only
  have hA : ∀ r ℓ, X0.embA r ℓ ∉ F2 := embA_notF2 advX 0
  have hin : ∀ q, inp1f X0.kA X0.embA X0.adv q F2 = 0 := fun q => by
    unfold inp1f; rw [outT_zero _ _ _ _ (hA q.1)]; rfl
  have hch : ∀ (t : T2T) d k, (X0.blk2 t ((d, k) :: [])).1 F2 = 0 := fun t d k =>
    blk2_zero_at X0 F2 hA t _ (fun o hm hs => by
      obtain ⟨-, c, i, -, -, rfl⟩ := memF2 hm
      simp [posO] at hs)
  have hloc : ∀ a k, k ≠ 5 → ∀ r' c i, (X0.stepAt true l r [] a).loc (k, r') c i ∉ F2 :=
    fun a k hk r' c i hm => by
      obtain ⟨-, c', i', -, -, he⟩ := memF2 hm
      simp only [OLoc.step.injEq, Prod.mk.injEq] at he
      exact hk (by tauto)
  have h2 : ∀ a k s c, (X0.stepAt true l r [] a).inp2 (k, s) c F2 = 0 := fun a k s c => by
    show (if (k, s).1 = 0 then (X0.blk2 l _).1 F2 c (k, s).2 else
      if (k, s).1 = 1 then (X0.blk2 r _).1 F2 c (k, s).2 else 0) = 0
    rw [hch, hch]
    split_ifs <;> rfl
  have h0 : firstAcc (fun k => X0.accN true l r [] k F2) np.K = 0 := by
    apply firstAcc_eq hK
    · show (X0.stepAt true l r [] 0).ye F2 3 ∈ triv X0.kind2 true
      have hr := run_zero (X0.stepAt true l r [] 0) F2 3 (fun k hk => hloc 0 k (by omega))
        (fun k _ c s => hin _) (fun k _ s c => h2 0 k s c) 3 le_rfl
      have : (X0.stepAt true l r [] 0).ye F2 3 = 0 := by
        funext c
        show ((X0.stepAt true l r [] 0).code true).lbit
          ((X0.stepAt true l r [] 0).run F2 3 true true c +
            (X0.stepAt true l r [] 0).flt F2 (3, true) false true c) = 0
        rw [hr, flt_zero _ (fun c i => hloc 0 3 (by omega) true c i)]
        simp only [Pi.zero_apply, add_zero]
        exact lbit_zero _
      rw [this]; exact (triv _ _).zero_mem
    · intro j hj; omega
  rw [h0]
  have hr5 := run_zero (X0.stepAt true l r [] 0) F2 5 (fun k hk => hloc 0 k (by omega))
    (fun k _ c s => hin _) (fun k _ s c => h2 0 k s c) 5 le_rfl
  have hp5 : (X0.stepAt true l r [] 0).prog[5]? = some (.ec true false) := rfl
  rw [(X0.stepAt true l r [] 0).run_some hp5, hr5]
  funext i
  simp only [Model.step, if_true, Bool.false_eq_true, if_false, Pi.zero_apply, zero_add]
  have : (X0.stepAt true l r [] 0).inp1 ((X0.stepAt true l r [] 0).rd 5 c, false) F2 = 0 := hin _
  rw [this, zero_add]
  show (if embG (.fac 0 (.inl (.step [] 0 (5, false) c i))) ∈ F2 then
    advX F2 (embG (.fac 0 (.inl (.step [] 0 (5, false) c i)))) false false else 0) = v4 c i
  by_cases h : c.val < 2 ∧ i.val < 2
  · rw [if_pos ((memF2' c i).mpr h)]; simp [advX, v4, h]
  · rw [if_neg (fun h' => h ((memF2' c i).mp h'))]; simp only [v4, if_neg h]

/-- the X pattern of the |0>_L delivered by factory 0 under `F2` -/
lemma inp2_F2_zero (c : Fin 7) : (M advX).inp2 (0, false) c F2 = v4 c := by
  show ((ctx advX 0).blk2 (tree 0) []).1 F2 c false = v4 c
  rw [tree0, SteaneK.zero2K]
  exact blk2_root_F2 _ (by simp [SteaneK.np2K, SteaneK.tabK]) _ _ c

/-- inner EC of a column with a clean ancilla and no fault (X sector) -/
def ecX (x : Fin 7 → Fin 7 → ZMod 2) : Fin 7 → Fin 7 → ZMod 2 := fun c => x c + Steane.code.dec (x c)

/-- outer EC with a clean outer ancilla and no fault (X sector) -/
def ec2X (x : Fin 7 → Fin 7 → ZMod 2) : Fin 7 → Fin 7 → ZMod 2 :=
  fun c => x c + bmul (Steane.code.dec (fun c' => Steane.code.lbit (x c')) c) Steane.code.lrep

def w3 : Fin 7 → Fin 7 → ZMod 2 := fun c i => if c.val < 2 ∧ i.val < 3 then 1 else 0
def w5 : Fin 7 → Fin 7 → ZMod 2 := fun c i =>
  if c.val < 2 then (if i.val < 3 then 1 else 0) else if c.val = 2 then 1 else 0

lemma e3 : ecX v4 = w3 := by
  funext c i; fin_cases c <;> fin_cases i <;> decide

lemma lb3 : (fun c => Steane.code.lbit (w3 c)) = fun c => if c.val < 2 then 1 else 0 := by
  funext c; fin_cases c <;> decide

lemma e5 : ec2X w3 = w5 := by
  funext c i
  unfold ec2X
  rw [lb3]
  fin_cases c <;> fin_cases i <;> decide

lemma e7 : ecX w5 = w5 := by
  funext c i; fin_cases c <;> fin_cases i <;> decide

lemma lb5 : (fun c => Steane.code.lbit (w5 c)) = fun c => if c.val < 3 then 1 else 0 := by
  funext c; fin_cases c <;> decide

theorem final_calc2 :
    Steane.code.lbit (fun c => Steane.code.lbit (ecX (ec2X (ecX v4)) c)) ≠ 0 := by
  rw [e3, e5, e7, lb5]; decide

/-- **(d)**: faults only inside the outer |0>_L factory (4 CX locations of the root survivor's
inner ECb, attempt 0) cause an X logical error of the output, through the whole program -/
theorem nonvacuous_outer :
    ((M advX).code2 false).lbit ((M advX).ye F2 8) ≠ 0 := by
  have hf : ∀ k r side s c, (M advX).flt F2 (k, r) side s c = 0 := fun k r side s c =>
    flt_zero _ (fun c i => notF2 (by simp [G2])) _ _ _
  have hi : ∀ q, (M advX).inp1 q F2 = 0 := inp1_F2 advX
  have h4 : ∀ s c, (M advX).inp2 (4, s) c F2 = 0 := fun s c => inp2_F2_other advX 4 (by simp) s c
  have h5 : ∀ s c, (M advX).inp2 (5, s) c F2 = 0 := fun s c => inp2_F2_other advX 5 (by simp) s c
  have r1 : (M advX).run F2 1 () false = v4 := by
    rw [(M advX).run_some (rfl : (M advX).prog[0]? = some (.new2 ()))]
    funext c
    simp only [Model.step, if_true]
    exact inp2_F2_zero c
  have r2 : (M advX).run F2 2 () false = v4 := by
    rw [(M advX).run_some (rfl : (M advX).prog[1]? = some (.idle ()))]
    funext c i
    simp only [Model.step, if_true, hf, Pi.zero_apply, add_zero]
    rw [r1]
  have r3 : (M advX).run F2 3 () false = ecX v4 := by
    rw [(M advX).run_some (rfl : (M advX).prog[2]? = some (.ec false ()))]
    funext c i
    simp only [Model.step, Model.seen, if_true, hf, hi, Pi.zero_apply, add_zero, zero_add]
    rw [r2]; rfl
  have r4 : (M advX).run F2 4 () false = ecX v4 := by
    rw [(M advX).run_some (rfl : (M advX).prog[3]? = some (.ec true ()))]
    funext c i
    simp only [Model.step, if_true, Bool.false_eq_true, if_false, hf, hi, Pi.zero_apply,
      add_zero]
    rw [r3]
  have r5' : (M advX).run F2 5 () false = ec2X ((M advX).run F2 4 () false) := by
    rw [(M advX).run_some (rfl : (M advX).prog[4]? = some (.ec2 false ()))]
    funext c i
    have hc : ∀ s, (M advX).code s = Steane.code := fun _ => rfl
    have hc2 : ∀ s, (M advX).code2 s = Steane.code := fun _ => rfl
    have hy : (M advX).yo F2 4 ((M advX).run F2 4) (.ec2 false ()) =
        fun c' => Steane.code.lbit ((M advX).run F2 4 () false c') := by
      funext c'
      show ((M advX).code false).lbit ((M advX).inp2 (4, false) c' F2 +
        (M advX).run F2 4 () false c' + (M advX).flt F2 (4, false) true false c' +
        (M advX).flt F2 (4, true) true false c') = _
      rw [h4, hf, hf, hc, zero_add, add_zero, add_zero]
    simp only [Model.step, if_true, hf, Pi.zero_apply, add_zero, zero_add, hc, hc2, ec2X, hy]
  have r5 : (M advX).run F2 5 () false = ec2X (ecX v4) := by rw [r5', r4]
  have r6 : (M advX).run F2 6 () false = ec2X (ecX v4) := by
    rw [(M advX).run_some (rfl : (M advX).prog[5]? = some (.ec2 true ()))]
    funext c i
    simp only [Model.step, if_true, Bool.false_eq_true, if_false, hf, h5, Pi.zero_apply,
      add_zero]
    rw [r5]
  have r7 : (M advX).run F2 7 () false = ecX (ec2X (ecX v4)) := by
    rw [(M advX).run_some (rfl : (M advX).prog[6]? = some (.ec false ()))]
    funext c i
    simp only [Model.step, Model.seen, if_true, hf, hi, Pi.zero_apply, add_zero, zero_add]
    rw [r6]; rfl
  have r8 : (M advX).run F2 8 () false = ecX (ec2X (ecX v4)) := by
    rw [(M advX).run_some (rfl : (M advX).prog[7]? = some (.ec true ()))]
    funext c i
    simp only [Model.step, if_true, Bool.false_eq_true, if_false, hf, hi, Pi.zero_apply,
      add_zero]
    rw [r7]
  have hy : (M advX).ye F2 8 = fun c => Steane.code.lbit (ecX (ec2X (ecX v4)) c) := by
    funext c
    show ((M advX).code false).lbit ((M advX).run F2 8 () false c) = _
    rw [r8]; rfl
  rw [hy]
  exact final_calc2

end Run

end AuditNV

#print axioms AuditNV.nonvacuous_inner
#print axioms AuditNV.nonvacuous_outer

end FTQC
