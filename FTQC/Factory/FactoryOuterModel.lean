/-
Stage 11A, part 2: the raw outer preparation and the outer check step as models of the stage-9
machine, with the inner readings delivered by the inner factories of stage 10B; their
contracts (`Valid`), and the evolution of the logical values of the frames (via T2).

Types (one outer purification tree):
* `ORd` (inner readings / inner ancillas): `leaf p k` = the inner ancilla consumed by op `k` of
  the raw preparation at tree position `p` (a NEW data ancilla, or the ancilla of an ECa/ECb);
  `step p a k c` = the ancilla of op `k` (4 = ECa, 5 = ECb) of attempt `a` of the check at `p`,
  at column `c`. A reading is `(r, s)`, `r : ORd`, sector `s`.
* `OLoc` (physical locations of the outer tree, outside the inner ancilla trees):
  `leaf p κ i` = location class `κ = (op, role)` of the raw preparation at `p`, coordinate `i`
  (the column is the block, `op`'s block); `step p a κ c i` = class `κ` of attempt `a` of the
  check at `p`, column `c`, coordinate `i`.
* `OEv` (inner decoding events): `leaf p k` = the EC event of op `k` of the raw preparation;
  `step p a k c` = the event of op `k` (3 = partner measurement, 4 = ECa, 5 = ECb) of attempt `a`
  at column `c`.
Everything is parametrized (`OCtx`) by the outer kind, an embedding `embO : OLoc → S`, an
embedding of the inner ancilla trees `embA : ORd → Loc → S` and the adversary of stage 9.

The inner split. A reading's small part is `d1z`: the factory's `d1f` if the reading is not
junk, and the whole honest pattern if it is junk (so the frame `inp1 + d1z` of a junk reading
is `0`). This is allowed by `Valid` (its inner fields constrain only non-junk readings) and makes
every frame lie in the trivial group of the reading (`aCz`), unconditionally.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Tree.TreeInduction
import FTQC.Tree.TreeFail
import FTQC.Tree.TreeNode
import FTQC.Cover.Substitution
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry
import FTQC.Shared.SharedOther
import FTQC.Shared.SharedTwo
import FTQC.Shared.SharedAddr
import FTQC.Columns.Closure
import FTQC.Columns.Columns
import FTQC.Columns.OuterCone
import FTQC.Columns.ClosureCol
import FTQC.Shared.SharedG
import FTQC.Shared.SharedTwoG
import FTQC.Columns.OuterConeG
import FTQC.Columns.ClosureColG
import FTQC.Cover.CardForms
import FTQC.Steane.SteaneInstance
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem
import FTQC.Circuit.ConeTwo
import FTQC.Factory.FactoryInnerLeaf
import FTQC.Factory.FactoryInnerTree
import FTQC.Factory.FactoryInnerGood
import FTQC.Factory.FactoryInnerPack
import FTQC.Factory.FactoryOuterLeaf

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace FactoryOuter

open ConeSem FactoryInner Stage3

/-! ## 1. Types -/

/-- inner readings (inner ancillas) of an outer tree -/
inductive ORd
  | leaf (p : TPos) (k : ℕ)
  | step (p : TPos) (a : ℕ) (k : ℕ) (c : Fin 7)
  deriving DecidableEq

/-- physical locations of an outer tree (outside the inner ancilla trees) -/
inductive OLoc
  | leaf (p : TPos) (κ : ℕ × Bool) (i : Fin 7)
  | step (p : TPos) (a : ℕ) (κ : ℕ × Bool) (c : Fin 7) (i : Fin 7)
  deriving DecidableEq

/-- inner decoding events of an outer tree -/
inductive OEv
  | leaf (p : TPos) (k : ℕ)
  | step (p : TPos) (a : ℕ) (k : ℕ) (c : Fin 7)
  deriving DecidableEq

/-- kind of an inner reading (`true` = |+>, `false` = |0>): leaf readings by their op (data kind
for `new`, |+> for ECa, |0> for ECb); step readings: op 4 = ECa (|+>), op 5 = ECb (|0>) -/
def kindO (kind2 : Bool) : ORd → Bool
  | .leaf _ k => opKind kind2 (leafProg kind2)[k]?
  | .step _ _ k _ => decide (k = 4)

/-- the parameters of an outer tree: outer kind (`false` = |0>_L, `true` = |+>_L), embedding of
the outer-tree locations, embedding of the inner ancilla trees, adversary -/
structure OCtx (S : Type*) where
  kind2 : Bool
  embO : OLoc → S
  embA : ORd → Loc → S
  adv : Finset S → S → V

/-- a block's data: fault set → column → sector → pattern -/
abbrev Hon (S : Type*) := Finset S → Fin 7 → Bool → Fin 7 → ZMod 2

/-- static latest-step cone of a block: locations (column, sector, coordinate) and readings
(column, sector) -/
abbrev Stat (S : Type*) := (Fin 7 → Bool → Fin 7 → Finset S) × (Fin 7 → Bool → List (ORd × Bool))

/-- the trivial outer code of a one-level program -/
def codeU : Code Unit := trivialCode Unit (fun _ => 1) (Pi.evalAddMonoidHom (fun _ => ZMod 2) ()) rfl

/-- the trivial outer code on the columns (the check step never decodes at the outer level) -/
def code7 : Code (Fin 7) := trivialCode (Fin 7) (fun _ => 1) Steane.par Steane.ones_par

/-- the check step of sector `x`: `B` (`true`) is the partner, `A` (`false`) the survivor -/
def cxOf (x : Bool) : Op Bool := if x then .cx true false else .cx false true

/-- **The outer check step of sector `x`** (`filters._step_program`): the two inputs enter as
outer readings (ops 0, 1), transversal CX (op 2: `A → B` for X, `B → A` for Z), the partner's
destructive decoded measurement in sector `x` (op 3), ECa (op 4) and ECb (op 5) on the
survivor. -/
def stepProg (x : Bool) : List (Op Bool) :=
  [.new2 false, .new2 true, cxOf x, .meas x true, .ec false false, .ec true false]

/-- op index of the survivor's correction event of sector `s` -/
def fe (s : Bool) : ℕ := if s then 5 else 4

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

/-- the readings' kinds -/
abbrev kA : ORd → Bool := kindO X.kind2

/-! ## 2. The inner split with junk readings zeroed -/

/-- small part of an inner reading: the factory's choice if not junk, the honest pattern if
junk -/
noncomputable def d1z (q : ORd × Bool) (F : Finset S) : Fin 7 → ZMod 2 :=
  if F ∈ J1f X.kA X.embA X.adv q then inp1f X.kA X.embA X.adv q F else d1f X.kA X.embA X.adv q F

/-- every frame of an inner reading lies in its trivial group (junk readings have frame `0`) -/
theorem aCz (q : ORd × Bool) (F : Finset S) :
    inp1f X.kA X.embA X.adv q F + X.d1z q F ∈ triv (X.kA q.1) q.2 := by
  unfold d1z
  split_ifs with h
  · rw [pi_add_self]; exact (triv _ _).zero_mem
  · exact (c1 X.kA X.embA X.adv q F h).1

theorem d1z_dirt (q : ORd × Bool) (F : Finset S) (i : Fin 7) (hF : F ∉ J1f X.kA X.embA X.adv q)
    (h : X.d1z q F i ≠ 0) : F ∈ D1f X.kA X.embA X.adv q i := by
  unfold d1z at h
  rw [if_neg hF] at h
  exact (c1 X.kA X.embA X.adv q F hF).2 i h

/-- the logical value of the frame of a stabilizer-type reading is `0` -/
theorem L_aCz (q : ORd × Bool) (F : Finset S) (h : X.kA q.1 = q.2) :
    Steane.par (inp1f X.kA X.embA X.adv q F + X.d1z q F) = 0 := by
  have h1 := X.aCz q F
  rw [triv_stb h] at h1
  exact Steane.code.L_stb h1

/-! ## 3. The raw outer preparation as a one-level model -/

/-- **The raw outer preparation at position `p`**: one-level model (`Cc = Unit`) on the 7 blocks,
Steane code, inner readings from the inner factories. -/
noncomputable def leafM (p : TPos) : Model S (Fin 7) Unit ORd (Fin 7) where
  code := fun _ => Steane.code
  code2 := fun _ => codeU
  prog := leafProg X.kind2
  loc := fun κ _ i => X.embO (.leaf p κ i)
  rd := fun k _ => .leaf p k
  K2loc := fun _ _ _ => ∅
  K2anc := fun _ _ => []
  J1 := J1f X.kA X.embA X.adv
  D1 := D1f X.kA X.embA X.adv
  stb1 := stb1f X.kA
  J2 := fun _ => ∅
  D2 := fun _ _ => ∅
  stb2 := fun _ => false
  adv := X.adv
  inp1 := inp1f X.kA X.embA X.adv
  inp2 := fun _ _ _ _ => 0

/-- the split of the raw preparation -/
noncomputable def leafQ : Split S (Fin 7) Unit ORd := ⟨X.d1z, fun _ _ _ _ => 0, fun _ _ _ => 0⟩

theorem leaf_valid (p : TPos) : (X.leafM p).Valid X.leafQ where
  c1_nrm r F _ := triv_le_nrm _ _ (X.aCz r F)
  c1_stb r F _ hs := by
    have h := X.aCz r F
    rw [triv_stb (of_decide_eq_true hs)] at h
    exact h
  c1_dirt r F i hF hi := X.d1z_dirt r F i hF hi
  c2_nrm q c F _ := by
    show (0 : Fin 7 → ZMod 2) + 0 ∈ Steane.Nrm
    rw [add_zero]; exact Steane.Nrm.zero_mem
  c2_dirt q c F i _ hi := absurd rfl hi
  o_nrm q F _ := AddSubgroup.mem_top _
  o_stb q F _ hs := absurd hs (by simp [leafM])
  o_dirt q F c _ hc := absurd rfl hc

/-! ## 4. The outer check step as a two-level model -/

/-- **The check step of sector `x`, attempt `a`, at position `p`**: two-level model
(`Cc = Fin 7`, blocks `A = false`, `B = true`); the outer readings `(0, s)` / `(1, s)` are the
survivor / partner inputs with honest patterns `inA`, `inB` and latest-step cones `sA`, `sB`. -/
noncomputable def stepM (x : Bool) (p : TPos) (a : ℕ) (sA sB : Stat S) (inA inB : Hon S) :
    Model S (Fin 7) (Fin 7) ORd Bool where
  code := fun _ => Steane.code
  code2 := fun _ => code7
  prog := stepProg x
  loc := fun κ c i => X.embO (.step p a κ c i)
  rd := fun k c => .step p a k c
  K2loc := fun q c i => if q.1 = 0 then sA.1 c q.2 i else if q.1 = 1 then sB.1 c q.2 i else ∅
  K2anc := fun q c => if q.1 = 0 then sA.2 c q.2 else if q.1 = 1 then sB.2 c q.2 else []
  J1 := J1f X.kA X.embA X.adv
  D1 := D1f X.kA X.embA X.adv
  stb1 := stb1f X.kA
  J2 := fun _ => ∅
  D2 := fun _ _ => ∅
  stb2 := fun _ => false
  adv := X.adv
  inp1 := inp1f X.kA X.embA X.adv
  inp2 := fun q c F => if q.1 = 0 then inA F c q.2 else if q.1 = 1 then inB F c q.2 else 0

/-- the split of a check step: the inputs' small parts are `honest + frame` -/
noncomputable def stepQ (inA frA inB frB : Hon S) : Split S (Fin 7) (Fin 7) ORd where
  d1 := X.d1z
  d2 := fun q c F => if q.1 = 0 then inA F c q.2 + frA F c q.2
    else if q.1 = 1 then inB F c q.2 + frB F c q.2 else 0
  oy := fun _ _ _ => 0

/-- the inner contract of a delivered block (the `c2` fields of stage 9): if no reading of
the latest-step cone at column `c` in sector `s` is junk, the frame is in `Nrm` and the small
part (`honest + frame`) is supported on the dirty coordinates of that cone -/
def C2ok (st : Stat S) (inX frX : Hon S) : Prop :=
  ∀ F c s, (∀ a ∈ st.2 c s, F ∉ J1f X.kA X.embA X.adv a) →
    frX F c s ∈ Steane.Nrm ∧ ∀ i, (inX F c s + frX F c s) i ≠ 0 →
      (∃ ℓ ∈ st.1 c s i, ℓ ∈ F) ∨ ∃ a ∈ st.2 c s, F ∈ D1f X.kA X.embA X.adv a i

variable {X}

theorem step_valid {x : Bool} {p : TPos} {a : ℕ} {sA sB : Stat S} {inA frA inB frB : Hon S}
    (hA : X.C2ok sA inA frA) (hB : X.C2ok sB inB frB) :
    (X.stepM x p a sA sB inA inB).Valid (X.stepQ inA frA inB frB) where
  c1_nrm r F _ := triv_le_nrm _ _ (X.aCz r F)
  c1_stb r F _ hs := by
    have h := X.aCz r F
    rw [triv_stb (of_decide_eq_true hs)] at h
    exact h
  c1_dirt r F i hF hi := X.d1z_dirt r F i hF hi
  c2_nrm q c F hJ := by
    show (if q.1 = 0 then inA F c q.2 else if q.1 = 1 then inB F c q.2 else 0) +
      (if q.1 = 0 then inA F c q.2 + frA F c q.2
        else if q.1 = 1 then inB F c q.2 + frB F c q.2 else 0) ∈ Steane.Nrm
    have hJ' : ∀ b ∈ (if q.1 = 0 then sA.2 c q.2 else if q.1 = 1 then sB.2 c q.2 else []),
        F ∉ J1f X.kA X.embA X.adv b := hJ
    split_ifs at hJ' ⊢ with h0 h1
    · rw [pi_add_self_left]; exact (hA F c q.2 hJ').1
    · rw [pi_add_self_left]; exact (hB F c q.2 hJ').1
    · rw [add_zero]; exact Steane.Nrm.zero_mem
  c2_dirt q c F i hJ hi := by
    have hJ' : ∀ b ∈ (if q.1 = 0 then sA.2 c q.2 else if q.1 = 1 then sB.2 c q.2 else []),
        F ∉ J1f X.kA X.embA X.adv b := hJ
    have hi' : (if q.1 = 0 then inA F c q.2 + frA F c q.2
        else if q.1 = 1 then inB F c q.2 + frB F c q.2 else 0) i ≠ 0 := hi
    show (∃ ℓ ∈ (if q.1 = 0 then sA.1 c q.2 i else if q.1 = 1 then sB.1 c q.2 i else ∅), ℓ ∈ F) ∨
      ∃ b ∈ (if q.1 = 0 then sA.2 c q.2 else if q.1 = 1 then sB.2 c q.2 else []),
        F ∈ D1f X.kA X.embA X.adv b i
    split_ifs at hJ' hi' ⊢ with h0 h1
    · exact (hA F c q.2 hJ').2 i hi'
    · exact (hB F c q.2 hJ').2 i hi'
    · exact absurd rfl hi'
  o_nrm q F _ := AddSubgroup.mem_top _
  o_stb q F _ hs := absurd hs (by simp [stepM])
  o_dirt q F c _ hc := absurd rfl hc

end OCtx

/-! ## 5. Generic facts on models -/

section Generic

variable {S : Type*} [DecidableEq S] [Fintype S] {Cc R1 : Type*} [Fintype Cc] [DecidableEq Cc]
  [DecidableEq R1] {B : Type} [DecidableEq B]

lemma ftmAt_eq (M : Model S (Fin 7) Cc R1 B) (Q : Split S (Fin 7) Cc R1) {F : Finset S} {k : ℕ}
    {op : Op B} (h : M.prog[k]? = some op) (hev : op.isEv = true) (c : Cc) :
    M.ftmAt Q F k c = M.ftm Q F k (M.run F k) (M.split Q F k) op c := by
  simp [Model.ftmAt, h, hev]

/-- **An inner event whose decoder fails is bad** (T1): a reading of its cone is junk or more
than one coordinate of the cone is dirty. -/
theorem bad_of_ftm (M : Model S (Fin 7) Cc R1 B) (Q : Split S (Fin 7) Cc R1) (hQ : M.Valid Q)
    (ht : ∀ s, (M.code s).t = 1) {F : Finset S} {k : ℕ} {c : Cc} (h : M.ftmAt Q F k c ≠ 0) :
    F ∈ Closure.coneBad M.J1 M.D1 (M.Lc (ecOf M.prog k) c) (M.Ac (ecOf M.prog k) c) 1 := by
  have h1 := M.T1 Q hQ k c F ((M.mem_Fail Q).mpr h)
  rw [ht] at h1
  exact Closure.mem_coneBad.mpr h1

lemma ne_of_L {L : (Fin 7 → ZMod 2) →+ ZMod 2} {x : Fin 7 → ZMod 2} (h : L x ≠ 0) : x ≠ 0 := by
  intro h0; rw [h0, map_zero] at h; exact h rfl

end Generic

/-! ## 6. One-level models on 7 blocks: the frames' logical values -/

section OneLevel

variable {S : Type*} [DecidableEq S] [Fintype S] {R1 : Type*} [DecidableEq R1]
variable (M : Model S (Fin 7) Unit R1 (Fin 7)) (Q : Split S (Fin 7) Unit R1) (F : Finset S)

/-- the logical values of the frames after `n` ops, as a vector (sector, block) -/
def Lv (n : ℕ) : E := fun s b => M.frL Q F n b s ()

variable {M Q F}

lemma Lv_zero : Lv M Q F 0 = 0 := by
  funext s b; simp [Lv, Model.frL, Model.split]

lemma Lv_new {n : ℕ} {b : Fin 7} (h : M.prog[n]? = some (.new b)) :
    Lv M Q F (n + 1) = fun s b' => if b' = b then (M.code s).L (M.aC Q F (M.rd n (), s))
      else Lv M Q F n s b' := by
  funext s b'
  simp only [Lv]
  rw [M.T2 Q F n _ h]
  rfl

lemma Lv_idle {n : ℕ} {b : Fin 7} (h : M.prog[n]? = some (.idle b)) :
    Lv M Q F (n + 1) = Lv M Q F n := by
  funext s b'
  simp only [Lv]
  rw [M.T2 Q F n _ h]
  rfl

lemma Lv_cx {n : ℕ} {c0 t : Fin 7} (h : M.prog[n]? = some (.cx c0 t)) :
    Lv M Q F (n + 1) = act (.cx c0 t) (Lv M Q F n) := by
  funext s b'
  simp only [Lv]
  rw [M.T2 Q F n _ h]
  cases s
  · by_cases h1 : b' = t
    · subst h1; simp [Model.lstep, act, Lv]
    · simp [Model.lstep, act, h1, Lv]
  · by_cases h1 : b' = c0
    · subst h1; simp [Model.lstep, act, Lv]
    · simp [Model.lstep, act, h1, Lv]

/-- the term an inner EC op `k` of sector `s0` adds to the logical value of sector `s` of its
block: the failure term in its own sector, the ancilla frame's logical value in the other -/
def ecT (M : Model S (Fin 7) Unit R1 (Fin 7)) (Q : Split S (Fin 7) Unit R1) (F : Finset S)
    (k : ℕ) (s s0 : Bool) : ZMod 2 :=
  if s = s0 then (M.code s).L (M.ftmAt Q F k ()) else (M.code s).L (M.aC Q F (M.rd k (), s))

lemma Lv_ec {n : ℕ} {s0 : Bool} {b : Fin 7} (h : M.prog[n]? = some (.ec s0 b)) :
    Lv M Q F (n + 1) = fun s b' => Lv M Q F n s b' + if b' = b then ecT M Q F n s s0 else 0 := by
  funext s b'
  simp only [Lv, ecT]
  rw [M.T2 Q F n _ h]
  simp only [Model.lstep]
  by_cases h1 : b' = b
  · subst h1
    by_cases h2 : s = s0
    · subst h2; simp [Model.ftmAt, h, Op.isEv]
    · simp [h2]
  · simp [h1]

/-- phase 1: the seven `new` ops -/
theorem Lv_news (hnew : ∀ j : Fin 7, M.prog[j.val]? = some (.new j)) :
    ∀ j ≤ 7, ∀ s b, Lv M Q F j s b =
      if b.val < j then (M.code s).L (M.aC Q F (M.rd b.val (), s)) else 0 := by
  intro j
  induction j with
  | zero => intro _ s b; simp [Lv_zero]
  | succ j ih =>
    intro hj s b
    rw [Lv_new (hnew ⟨j, by omega⟩)]
    simp only
    by_cases hb : b = ⟨j, by omega⟩
    · subst hb; simp
    · have hv : b.val ≠ j := fun h => hb (Fin.ext h)
      rw [if_neg hb, ih (by omega) s b]
      by_cases h1 : b.val < j
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

/-- phase 2: a list of CX and idle ops propagates the logical values (`oprop`) -/
theorem Lv_oprop : ∀ (os : List (Op (Fin 7))) (n : ℕ),
    (∀ j < os.length, M.prog[n + j]? = os[j]?) → os.all isMid = true →
    Lv M Q F (n + os.length) = oprop os (Lv M Q F n)
  | [], n, _, _ => rfl
  | o :: os, n, hos, hmid => by
    have h0 : M.prog[n]? = some o := by simpa using hos 0 (by simp)
    simp only [List.all_cons, Bool.and_eq_true] at hmid
    have h1 : Lv M Q F (n + 1) = opAct o (Lv M Q F n) := by
      cases o with
      | cx c t => exact Lv_cx h0
      | idle b => exact Lv_idle h0
      | _ => simp [isMid] at hmid
    have hrest : ∀ j < os.length, M.prog[n + 1 + j]? = os[j]? := by
      intro j hj
      have := hos (j + 1) (by simp; omega)
      rw [show n + 1 + j = n + (j + 1) by omega, this]
      simp
    have := Lv_oprop os (n + 1) hrest hmid.2
    rw [oprop_cons, ← h1, ← this]
    congr 1
    simp; omega

/-- phase 3: a round of seven EC ops of sector `s0` on the blocks `0..6` -/
theorem Lv_round {n0 : ℕ} {s0 : Bool} (hr : ∀ j : Fin 7, M.prog[n0 + j.val]? = some (.ec s0 j)) :
    ∀ j ≤ 7, ∀ s b, Lv M Q F (n0 + j) s b =
      Lv M Q F n0 s b + if b.val < j then ecT M Q F (n0 + b.val) s s0 else 0 := by
  intro j
  induction j with
  | zero => intro _ s b; simp
  | succ j ih =>
    intro hj s b
    rw [show n0 + (j + 1) = n0 + j + 1 by omega, Lv_ec (hr ⟨j, by omega⟩)]
    simp only
    by_cases hb : b = ⟨j, by omega⟩
    · subst hb
      rw [if_pos rfl, ih (by omega) s _]
      simp
    · have hv : b.val ≠ j := fun h => hb (Fin.ext h)
      rw [if_neg hb, add_zero, ih (by omega) s b]
      by_cases h1 : b.val < j
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

end OneLevel

/-! ## 7. The raw preparation: the outer split of its output -/

theorem prog_ra1 : ∀ (kind2 : Bool) (j : Fin 7), (leafProg kind2)[26 + j.val]? = some (.ec false j) := by
  decide
theorem prog_rb1 : ∀ (kind2 : Bool) (j : Fin 7), (leafProg kind2)[33 + j.val]? = some (.ec true j) := by
  decide
theorem prog_ra2 : ∀ (kind2 : Bool) (j : Fin 7), (leafProg kind2)[40 + j.val]? = some (.ec false j) := by
  decide
theorem prog_rb2 : ∀ (kind2 : Bool) (j : Fin 7), (leafProg kind2)[47 + j.val]? = some (.ec true j) := by
  decide

namespace OCtx

variable {S : Type*} [DecidableEq S] [Fintype S] (X : OCtx S)

/-- the logical value of the failure term of the leaf event of op `k` -/
noncomputable def fL (p : TPos) (F : Finset S) (k : ℕ) : ZMod 2 :=
  Steane.par ((X.leafM p).ftmAt X.leafQ F k ())

/-- other-sector terms of the leaf ECs vanish (the ancilla is stabilizer-type there) -/
lemma ecT_other (p : TPos) (F : Finset S) {k : ℕ} {s0 : Bool} {b : Fin 7}
    (h : (leafProg X.kind2)[k]? = some (.ec s0 b)) (s : Bool) (hs : s ≠ s0) :
    ecT (X.leafM p) X.leafQ F k s s0 = 0 := by
  unfold ecT
  rw [if_neg hs]
  show Steane.par (inp1f X.kA X.embA X.adv (ORd.leaf p k, s) F + X.d1z (ORd.leaf p k, s) F) = 0
  apply X.L_aCz
  show opKind X.kind2 (leafProg X.kind2)[k]? = s
  rw [h]
  cases s <;> cases s0 <;> simp_all [opKind]

lemma ecT_own (p : TPos) (F : Finset S) (k : ℕ) (s : Bool) :
    ecT (X.leafM p) X.leafQ F k s s = X.fL p F k := by
  unfold ecT fL; rw [if_pos rfl]; rfl

/-- **The frames' logical values at the end of the raw preparation**: the data frames
propagated through the encoder, plus the failure terms of the two EC events of the sector at the
block. -/
theorem leaf_Lv (p : TPos) (F : Finset S) (s : Bool) (b : Fin 7) :
    Lv (X.leafM p) X.leafQ F 54 s b =
      oprop (midOps X.kind2) (Lv (X.leafM p) X.leafQ F 7) s b + X.fL p F (r1 s b) +
        X.fL p F (r2 s b) := by
  have hmid : Lv (X.leafM p) X.leafQ F 26 = oprop (midOps X.kind2) (Lv (X.leafM p) X.leafQ F 7) := by
    have := Lv_oprop (M := X.leafM p) (Q := X.leafQ) (F := F) (midOps X.kind2) 7
      (fun j hj => prog_mid X.kind2 ⟨j, by rw [midOps_len] at hj; exact hj⟩)
      (midOps_isMid X.kind2)
    rwa [midOps_len] at this
  have ha1 := Lv_round (M := X.leafM p) (Q := X.leafQ) (F := F) (n0 := 26) (s0 := false)
    (prog_ra1 X.kind2) 7 le_rfl s b
  have hb1 := Lv_round (M := X.leafM p) (Q := X.leafQ) (F := F) (n0 := 33) (s0 := true)
    (prog_rb1 X.kind2) 7 le_rfl s b
  have ha2 := Lv_round (M := X.leafM p) (Q := X.leafQ) (F := F) (n0 := 40) (s0 := false)
    (prog_ra2 X.kind2) 7 le_rfl s b
  have hb2 := Lv_round (M := X.leafM p) (Q := X.leafQ) (F := F) (n0 := 47) (s0 := true)
    (prog_rb2 X.kind2) 7 le_rfl s b
  rw [if_pos b.isLt] at ha1 hb1 ha2 hb2
  rw [hb2, ha2, hb1, ha1, hmid]
  cases s
  · rw [X.ecT_other p F (prog_rb2 X.kind2 b) false (by decide),
      X.ecT_other p F (prog_rb1 X.kind2 b) false (by decide), X.ecT_own, X.ecT_own]
    simp only [add_zero]; rfl
  · rw [X.ecT_other p F (prog_ra2 X.kind2 b) true (by decide),
      X.ecT_other p F (prog_ra1 X.kind2 b) true (by decide), X.ecT_own, X.ecT_own]
    simp only [add_zero]; rfl

/-- **Outer split of the raw preparation (gauge included).** If no first-round EC event of
sector `s` fails, the vector of the logical values of the frames of sector `s` of the seven
blocks, plus the failure terms of the second-round events, lies in the outer trivial group of
the prepared state in sector `s`. The logical values carried by the frames of the inner data
ancillas that are normalizer-type in sector `s` (gauge) are mapped by the encoder into that
group (`gauge`). -/
theorem leaf_outer (p : TPos) (F : Finset S) (s : Bool) (h1 : ∀ b, X.fL p F (r1 s b) = 0) :
    (fun b => Lv (X.leafM p) X.leafQ F 54 s b) + (fun b => X.fL p F (r2 s b)) ∈
      triv X.kind2 s := by
  have e : (fun b => Lv (X.leafM p) X.leafQ F 54 s b) + (fun b => X.fL p F (r2 s b)) =
      oprop (midOps X.kind2) (Lv (X.leafM p) X.leafQ F 7) s := by
    funext b
    show Lv (X.leafM p) X.leafQ F 54 s b + X.fL p F (r2 s b) = _
    rw [X.leaf_Lv p F s b, h1 b, add_zero, add_assoc, z2_add_self, add_zero]
  rw [e]
  apply gauge
  intro i hi
  have h7 := Lv_news (M := X.leafM p) (Q := X.leafQ) (F := F) (prog_new X.kind2) 7 le_rfl s i
  rw [if_pos i.isLt] at h7
  rw [h7]
  show Steane.par (inp1f X.kA X.embA X.adv (ORd.leaf p i.val, s) F +
    X.d1z (ORd.leaf p i.val, s) F) = 0
  apply X.L_aCz
  show opKind X.kind2 (leafProg X.kind2)[i.val]? = s
  rw [prog_new]; exact hi

end OCtx

end FactoryOuter

#print axioms FactoryOuter.OCtx.aCz
#print axioms FactoryOuter.OCtx.leaf_valid
#print axioms FactoryOuter.OCtx.step_valid
#print axioms FactoryOuter.bad_of_ftm
#print axioms FactoryOuter.OCtx.leaf_Lv
#print axioms FactoryOuter.OCtx.leaf_outer

end FTQC
