/-
AUDIT (independent): non-vacuity of `Assembly.steane_end_to_end`.

* `run_zero`: generic: the honest machine stays at 0 as long as no location of the first `N`
  ops is faulty and the readings consumed by those ops are 0.
* `outT_zero`, `blk2_zero`: the honest inner / outer factory output is 0 when no location of the
  factory is faulty.
* `sanity_empty`: for `F = ∅` the event of the theorem does not hold (every adversary).
* `nonvacuous_prog`: there are an adversary and a 4-element fault set (4 program CX locations of
  op 7) for which the event of the theorem holds.
-/
import Mathlib
import FTQC.Assembly.AssemblyMain

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset Pattern

namespace AuditNV

open ConeSem Stage3

lemma wt_zero {I : Type*} [Fintype I] : wt (0 : I → ZMod 2) = 0 := by
  simp [wt, supp]

lemma dec_zero {I : Type*} [Fintype I] (K : Code I) : K.dec 0 = 0 :=
  K.d3 0 (by rw [wt_zero]; exact Nat.zero_le _)

lemma lbit_zero {I : Type*} [Fintype I] (K : Code I) : K.lbit 0 = 0 := by
  simp [Code.lbit, dec_zero]

section Gen

variable {S I Cc R1 : Type*} {B : Type} [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype Cc] [DecidableEq Cc] [DecidableEq R1] [DecidableEq B]

lemma flt_zero (M : Model S I Cc R1 B) {F : Finset S} {κ : ℕ × Bool} (h : ∀ c i, M.loc κ c i ∉ F)
    (side s : Bool) (c : Cc) : M.flt F κ side s c = 0 := by
  funext i; simp [Model.flt, h c i]

/-- **generic**: zero faults on ops `< N` and zero consumed readings keep the state 0 -/
theorem run_zero (M : Model S I Cc R1 B) (F : Finset S) (N : ℕ)
    (hloc : ∀ k < N, ∀ r c i, M.loc (k, r) c i ∉ F)
    (h1 : ∀ k < N, ∀ c s, M.inp1 (M.rd k c, s) F = 0)
    (h2 : ∀ k < N, ∀ s c, M.inp2 (k, s) c F = 0) :
    ∀ n ≤ N, M.run F n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hx := ih (by omega)
    have hf : ∀ r side s c, M.flt F (n, r) side s c = 0 := fun r side s c =>
      flt_zero M (fun c i => hloc n (by omega) r c i) side s c
    have h1' : ∀ c s, M.inp1 (M.rd n c, s) F = 0 := h1 n (by omega)
    have h2' : ∀ s c, M.inp2 (n, s) c F = 0 := h2 n (by omega)
    rcases hp : M.prog[n]? with _ | op
    · rw [M.run_none hp, hx]
    · rw [M.run_some hp, hx]
      cases op with
      | new b => funext b' s c; simp [Model.step, h1']
      | new2 b => funext b' s c; simp [Model.step, h2']
      | cx c0 t => funext b' s c; simp [Model.step, hf]
      | idle b => funext b' s c; simp [Model.step, hf]
      | ec s0 b =>
        funext b' s c
        simp only [Model.step, Model.seen, hf, h1', Pi.zero_apply, add_zero, dec_zero]
        split_ifs <;> rfl
      | ec2 s0 b =>
        funext b' s c
        have hy : M.yo F n 0 (.ec2 s0 b) = 0 := by
          funext c'
          simp only [Model.yo, Model.seen, hf, h2', Pi.zero_apply, add_zero]
          exact lbit_zero _
        simp only [Model.step, hy, hf, h2', Pi.zero_apply, add_zero, dec_zero]
        split_ifs
        · funext i; simp [bmul]
        · rfl
        · rfl
      | meas s b => rfl
      | out s b => rfl

end Gen

section Inner

open FactoryInner

variable {S : Type*} [DecidableEq S]

lemma effSum_zero : ∀ (l : List LOp) (j : ℕ), effSum l j (fun _ => 0) = 0
  | [], _ => rfl
  | o :: os, j => by simp [effSum, ins_zero, prop_zero, effSum_zero os]

/-- the honest inner factory output is 0 when none of its locations is faulty -/
theorem outT_zero (kind : Bool) (emb : Loc → S) (adv : Finset S → S → V) (F : Finset S)
    (h : ∀ ℓ, emb ℓ ∉ F) : ∀ (t : NTree (Fin 7)) (p : TPos), outT kind emb adv F t p = 0 := by
  have hv : ∀ ℓ, val emb adv F ℓ = 0 := fun ℓ => val_of_not (h ℓ)
  intro t
  induction t with
  | leaf pi mu =>
    intro p
    simp only [outT, hv]
    rw [leafOut_eq]; exact effSum_zero _ _
  | node x tp l r ihl ihr =>
    intro p
    rw [outT_node]
    rw [ihl, ihr]
    funext s c
    simp [surv, hv]

end Inner

section Outer

open FactoryInner FactoryOuter

variable {S : Type*} [DecidableEq S] [Fintype S]

/-- the honest outer factory output is 0 when none of its locations is faulty -/
theorem blk2_zero (X : OCtx S) (F : Finset S) (hO : ∀ o, X.embO o ∉ F)
    (hA : ∀ r ℓ, X.embA r ℓ ∉ F) : ∀ (t : FactoryOuter.T2T) (p : TPos), (X.blk2 t p).1 F = 0 := by
  have hin : ∀ q, inp1f X.kA X.embA X.adv q F = 0 := fun q => by
    unfold inp1f; rw [outT_zero _ _ _ _ (hA q.1)]; rfl
  intro t
  induction t with
  | leaf pi mu =>
    intro p
    rw [X.blk2_leaf]
    have := run_zero (X.leafM p) F 54 (fun k _ r c i => hO _) (fun k _ c s => hin _)
      (fun k _ s c => rfl) 54 le_rfl
    funext c s i
    simp only
    rw [this]; rfl
  | node x np l r ihl ihr =>
    intro p
    rw [X.blk2_node]
    funext c s i
    simp only
    rw [run_zero _ F 6 (fun k _ r c i => hO _) (fun k _ c s => hin _) ?_ 6 le_rfl]
    · rfl
    · intro k _ s c
      show (if (k, s).1 = 0 then (X.blk2 l _).1 F c (k, s).2 else
        if (k, s).1 = 1 then (X.blk2 r _).1 F c (k, s).2 else 0) = 0
      rw [ihl, ihr]
      split_ifs <;> rfl

end Outer

section Run

open Assembly FactoryInner FactoryOuter

/-- `embG g` hits a member of `{embG g' | g' ∈ G}` only if `g ∈ G` (all of `G` in `Univ`) -/
lemma embG_mem_image {g : GLoc} {G : Finset GLoc} (hG : ∀ g' ∈ G, g' ∈ Univ)
    (h : embG g ∈ G.image embG) : g ∈ G := by
  obtain ⟨g', hg', he⟩ := Finset.mem_image.mp h
  have hu := hG g' hg'
  unfold embG at he
  rw [dif_pos hu] at he
  split_ifs at he with hg
  · have := congrArg Subtype.val (Option.some.inj he)
    simp only at this
    rw [← this]; exact hg'

/-- the program-only fault set: CX locations of op 7 (ECb), columns 0, 1, coordinates 0, 1 -/
def G0 : Finset GLoc :=
  {.prog (7, false) 0 0, .prog (7, false) 0 1, .prog (7, false) 1 0, .prog (7, false) 1 1}

noncomputable def F0 : Finset S := G0.image embG

lemma G0_univ : ∀ g ∈ G0, g ∈ Univ := by
  intro g hg
  simp only [G0, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact prog_mem_Univ (by norm_num)

lemma notF0 {g : GLoc} (h : g ∉ G0) : embG g ∉ F0 := fun h' => h (embG_mem_image G0_univ h')

/-- every adversary: the inner readings are 0 at `F0` -/
lemma inp1_F0 (adv : Finset S → S → V) (q : R1 × Bool) : (M adv).inp1 q F0 = 0 := by
  show inp1f kindG embAG adv q F0 = 0
  unfold inp1f
  rw [outT_zero _ _ _ _ ?_]
  · rfl
  intro ℓ
  rcases q with ⟨r | r, s⟩
  · simp only [embAG]
    split_ifs
    · exact notF0 (by simp [G0])
    · exact notF0 (by simp [G0])
  · simp only [embAG]
    split_ifs
    · exact notF0 (by simp [G0])
    · exact notF0 (by simp [G0])

lemma inp2_F0 (adv : Finset S → S → V) (q : ℕ × Bool) (c : Fin 7) : (M adv).inp2 q c F0 = 0 := by
  show ((ctx adv (tb q.1)).blk2 (tree (tb q.1)) []).1 F0 c q.2 = 0
  rw [blk2_zero (ctx adv (tb q.1)) F0 ?_ ?_]
  · rfl
  · intro o; exact notF0 (by simp [G0])
  · intro r ℓ
    show (if r ∈ oRds (tree (tb q.1)) [] then embG (.fac (tb q.1) (.inr (r, ℓ))) else embG (.dum ℓ)) ∉ F0
    split_ifs
    · exact notF0 (by simp [G0])
    · exact notF0 (by simp [G0])

/-- **(a) sanity**: no faults, no logical error (every adversary) -/
theorem sanity_empty (adv : Finset S → S → V) :
    ((M adv).code2 false).lbit ((M adv).ye ∅ 8) = 0 := by
  have h0 := run_zero (M adv) ∅ 10 (fun _ _ _ _ _ => Finset.notMem_empty _)
    (fun k _ c s => by
      show inp1f kindG embAG adv _ ∅ = 0
      unfold inp1f; rw [outT_zero _ _ _ _ (fun _ => Finset.notMem_empty _)]; rfl)
    (fun k _ s c => by
      show ((ctx adv (tb k)).blk2 (tree (tb k)) []).1 ∅ c s = 0
      rw [blk2_zero _ ∅ (fun _ => Finset.notMem_empty _) (fun _ _ => Finset.notMem_empty _)]; rfl)
    8 (by norm_num)
  have hy : (M adv).ye ∅ 8 = 0 := by
    funext c
    show ((M adv).code false).lbit ((M adv).run ∅ 8 () false c) = 0
    rw [h0]; exact lbit_zero _
  rw [hy]; exact lbit_zero _

/-- the adversary inserting `Y` on every side -/
def advY : Finset S → S → V := fun _ _ _ _ => 1

lemma memF0 (c i : Fin 7) : embG (.prog (7, false) c i) ∈ F0 ↔ (c.val < 2 ∧ i.val < 2) := by
  constructor
  · intro h
    have := embG_mem_image G0_univ h
    simp only [G0, Finset.mem_insert, Finset.mem_singleton, GLoc.prog.injEq] at this
    rcases this with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp
  · rintro ⟨hc, hi⟩
    apply Finset.mem_image_of_mem
    have hc' : c = 0 ∨ c = 1 := by
      rcases c with ⟨_ | _ | _, _⟩ <;> simp_all <;> omega
    have hi' : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | _, _⟩ <;> simp_all <;> omega
    rcases hc' with rfl | rfl <;> rcases hi' with rfl | rfl <;> simp [G0]

/-- the explicit decoded output patterns -/
def v4 : Fin 7 → Fin 7 → ZMod 2 := fun c i => if c.val < 2 ∧ i.val < 2 then 1 else 0

theorem final_calc : Steane.code.lbit (fun c => Steane.code.lbit (v4 c)) ≠ 0 := by decide

/-- **(b) non-vacuity**: an adversary and 4 faulty program locations (CX of op 7 at columns
0, 1, coordinates 0, 1) produce an X logical error of the output -/
theorem nonvacuous_prog :
    ((M advY).code2 false).lbit ((M advY).ye F0 8) ≠ 0 := by
  have h7 := run_zero (M advY) F0 7
    (fun k hk r c i => notF0 (by simp [G0]; omega))
    (fun k _ c s => inp1_F0 advY _) (fun k _ s c => inp2_F0 advY _ c) 7 le_rfl
  have hp7 : (M advY).prog[7]? = some (.ec true ()) := rfl
  have h8 : (M advY).run F0 8 () false = v4 := by
    rw [(M advY).run_some hp7, h7]
    funext c i
    simp only [Model.step, if_true, Bool.false_eq_true, if_false, Pi.zero_apply, zero_add,
      inp1_F0, Model.flt]
    show (if embG (.prog (7, false) c i) ∈ F0 then (1 : ZMod 2) else 0) = v4 c i
    by_cases h : c.val < 2 ∧ i.val < 2
    · rw [if_pos ((memF0 c i).mpr h)]; simp [v4, h]
    · rw [if_neg (fun h' => h ((memF0 c i).mp h'))]; simp only [v4, if_neg h]
  have hy : (M advY).ye F0 8 = fun c => Steane.code.lbit (v4 c) := by
    funext c
    show ((M advY).code false).lbit ((M advY).run F0 8 () false c) = _
    rw [h8]; rfl
  rw [hy]
  exact final_calc

end Run

end AuditNV

#print axioms AuditNV.run_zero
#print axioms AuditNV.sanity_empty
#print axioms AuditNV.nonvacuous_prog
#print axioms Assembly.steane_end_to_end

end FTQC
