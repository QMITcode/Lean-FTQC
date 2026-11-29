/-
Stage 5, T6: non-vacuity. Concrete instances with NONEMPTY junk and dirt events that satisfy
all hypotheses of
 (a) the disjoint-source tree theorem with per-node parameters (`tree_contract_node_addr`),
     for a complete tree of depth 2 (three checks, four leaves), both sectors;
 (b) the shared-source one-attempt theorem (`Shared.one_attempt`), with GENUINE sharing: the
     partner-side step dirt is caused by the survivor's latest-step source;
 (c) the two-level closure theorem (`Closure.TwoLevel.closure_pr`), inner `n = 2`, outer
     `n = 2`, radius 0 at both levels.
Every source has weight `p = 1/100`. The bounds are evaluated exactly (`norm_num`).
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

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace NV

open CoverAlgebra FilterCalculus Stage3

deriving instance DecidableEq for Addr

noncomputable def pp : ℝ := 1 / 100

lemma pp_nonneg : 0 ≤ pp := by norm_num [pp]

/-! ## (a) A depth-2 disjoint-source tree -/

/-- atoms: leaf junk / leaf dirt of the leaf at `[(d2,0),(d1,0)]`, per sector; the step of the
node at `[]` (`none`) or `[(d,0)]` (`some d`) -/
inductive AtA where
  | lj (d1 d2 s : Bool)
  | ld (d1 d2 s : Bool)
  | st (o : Option Bool)
  deriving DecidableEq, Fintype

def nposA : Option Bool → TPos
  | none => []
  | some d => [(d, 0)]

def ownerA : AtA → Addr
  | .lj d1 d2 _ => .leafA [(d2, 0), (d1, 0)]
  | .ld d1 d2 _ => .leafA [(d2, 0), (d1, 0)]
  | .st o => .stepA (nposA o) 0

def stA (q : TPos) (k : ℕ) : Finset AtA := univ.filter (fun a => ownerA a = .stepA q k)

def phA : Phys AtA Unit where
  leafJ q s := univ.filter (fun F => ∃ d1 d2 : Bool, q = [(d2, 0), (d1, 0)] ∧ AtA.lj d1 d2 s ∈ F)
  leafD q s _ := univ.filter (fun F => ∃ d1 d2 : Bool, q = [(d2, 0), (d1, 0)] ∧ AtA.ld d1 d2 s ∈ F)
  leafSrc q := univ.filter (fun a => ownerA a = .leafA q)
  St := stA
  Src q k _ := stA q k
  Mc q k _ := univ.filter (fun F => ∃ a ∈ stA q k, a ∈ F)
  f q k _ _ := univ.filter (fun F => ∃ a ∈ stA q k, a ∈ F)
  R _ _ := ∅
  Rstep _ _ := ∅

noncomputable def wA : AtA → ℝ := fun _ => pp

noncomputable def tpA : Params := ⟨1, 1, pp, fun _ => pp, 0⟩

noncomputable def lfA : NTree Unit := .leaf (fun _ => pp) (fun _ A => pp ^ A.card)

noncomputable def tA : NTree Unit :=
  .node false tpA (.node true tpA lfA lfA) (.node true tpA lfA lfA)

lemma unit_cases (A : Finset Unit) : A = ∅ ∨ A = {()} := by
  revert A; decide

lemma unit_ne {A : Finset Unit} (h : A.Nonempty) : A = {()} :=
  (unit_cases A).resolve_left (Finset.nonempty_iff_ne_empty.mp h)

/-- a single-atom contract (one coordinate): junk caused by atom `j`, dirt by atom `d` -/
lemma one_atom_contract {S : Type*} [DecidableEq S] [Fintype S] {w : S → ℝ} {T : Finset S}
    {J : Finset (Finset S)} {D : Unit → Finset (Finset S)} {j d : S} (hj : j ∈ T) (hd : d ∈ T)
    (hJ : ∀ F ∈ J, j ∈ F) (hD : ∀ F ∈ D (), d ∈ F) :
    Contract w T J D (w j) (fun A => w d ^ A.card) := by
  refine ⟨⟨{{j}}, fun F hF => ⟨{j}, Finset.mem_singleton_self _,
      Finset.singleton_subset_iff.mpr (hJ F hF)⟩,
    fun G hG => by rw [Finset.mem_singleton.mp hG]; exact Finset.singleton_subset_iff.mpr hj,
    by simp [weight, wpow]⟩, fun A hA => ?_⟩
  rw [unit_ne hA]
  refine ⟨{{d}}, fun F hF => ⟨{d}, Finset.mem_singleton_self _,
      Finset.singleton_subset_iff.mpr (hD F ((mem_momEv.mp hF).2 () (Finset.mem_singleton_self _)))⟩,
    fun G hG => by rw [Finset.mem_singleton.mp hG]; exact Finset.singleton_subset_iff.mpr hd,
    by simp [weight, wpow]⟩

lemma stA_npos (o : Option Bool) : stA (nposA o) 0 = {AtA.st o} := by
  ext a
  simp only [stA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  cases a with
  | lj d1 d2 s => simp [ownerA]
  | ld d1 d2 s => simp [ownerA]
  | st o' =>
    simp only [ownerA, Addr.stepA.injEq, and_true]
    constructor
    · intro h
      cases o <;> cases o' <;> simp_all [nposA]
    · rintro ⟨⟩; rfl

lemma step_contract (o : Option Bool) :
    StepContract wA (phA.Src (nposA o) 0) (phA.Mc (nposA o) 0) pp := by
  intro A hA
  rw [unit_ne hA]
  refine ⟨{{AtA.st o}}, fun F hF => ⟨{AtA.st o}, Finset.mem_singleton_self _, ?_⟩,
    fun G hG => ?_, by simp [weight, wpow, wA]⟩
  · obtain ⟨a, ha, haF⟩ := (Finset.mem_filter.mp ((mem_momEv.mp hF).2 ()
      (Finset.mem_singleton_self _))).2
    rw [stA_npos, Finset.mem_singleton] at ha
    rw [ha] at haF
    exact Finset.singleton_subset_iff.mpr haF
  · rw [Finset.mem_singleton.mp hG]
    show {AtA.st o} ⊆ ({()} : Finset Unit).biUnion fun _ => stA (nposA o) 0
    rw [stA_npos]; simp

lemma step_contract_f (o : Option Bool) (s : Bool) :
    StepContract wA (phA.Src (nposA o) 0) (phA.f (nposA o) 0 s) pp := step_contract o

lemma leaf_contract (d1 d2 s : Bool) :
    Contract wA (phA.leafSrc [(d2, 0), (d1, 0)]) (phA.leafJ [(d2, 0), (d1, 0)] s)
      (phA.leafD [(d2, 0), (d1, 0)] s) pp (fun A => pp ^ A.card) := by
  have h := one_atom_contract (w := wA) (T := phA.leafSrc [(d2, 0), (d1, 0)])
    (J := phA.leafJ [(d2, 0), (d1, 0)] s) (D := phA.leafD [(d2, 0), (d1, 0)] s)
    (j := AtA.lj d1 d2 s) (d := AtA.ld d1 d2 s) (by simp [phA, ownerA]) (by simp [phA, ownerA])
    (fun F hF => by
      obtain ⟨e1, e2, he, hF⟩ := (Finset.mem_filter.mp hF).2
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
      rw [he.1, he.2]; exact hF)
    (fun F hF => by
      obtain ⟨e1, e2, he, hF⟩ := (Finset.mem_filter.mp hF).2
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
      rw [he.1, he.2]; exact hF)
  exact h

lemma good_leaf (d1 d2 : Bool) : GoodN phA wA lfA [(d2, 0), (d1, 0)] :=
  fun s => leaf_contract d1 d2 s

lemma good_node (x : Bool) (o : Option Bool) (l r : NTree Unit)
    (hl : GoodN phA wA l ((false, 0) :: nposA o)) (hr : GoodN phA wA r ((true, 0) :: nposA o)) :
    GoodN phA wA (.node x tpA l r) (nposA o) := by
  intro k hk
  have hk0 : k = 0 := by simp [tpA] at hk; omega
  subst hk0
  refine ⟨hl, hr, fun c => Finset.Subset.refl _, fun c c' h => absurd (Subsingleton.elim c c') h,
    step_contract o, fun s => step_contract_f o s,
    ⟨∅, fun F hF => by simp [phA] at hF, fun G hG => by simp at hG, by simp [weight, tpA]⟩,
    fun F hF => by simp [phA] at hF⟩

theorem good_tA : GoodN phA wA tA [] :=
  good_node false none _ _ (good_node true (some false) _ _ (good_leaf false false)
    (good_leaf false true)) (good_node true (some true) _ _ (good_leaf true false)
    (good_leaf true true))

lemma mem_baseA {a : Addr} {x : AtA} : x ∈ phA.base a ↔ ownerA x = a := by
  cases a with
  | leafA q => simp [Phys.base, phA]
  | stepA q k => simp [Phys.base, phA, stA]

theorem hbaseA : ∀ a b : Addr, a ≠ b → Disjoint (phA.base a) (phA.base b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hab ((mem_baseA.mp h1).symm.trans (mem_baseA.mp h2))

noncomputable def t1A : NTree Unit := .node true tpA lfA lfA

/-- the numbers of the depth-1 blocks (exact) -/
lemma nums_t1A : numsN t1A = (fun s => if s then 137 / 1920 else 73 / 1200,
    fun s A => if A = ∅ then 25 / 24 else if s then 7 / 640 else 1 / 32) := by
  have pw : (({()} : Finset Unit)).powerset = {∅, {()}} := by decide
  have pc : powersetCard 1 (univ : Finset Unit) = {{()}} := by decide
  have pc' : powersetCard 1 ({()} : Finset Unit) = {{()}} := by decide
  refine Prod.ext (funext fun s => ?_) (funext fun s => funext fun A => ?_)
  · cases s <;>
    simp [t1A, lfA, numsN, nodeNumsF, nodeRho, rhoN, junkN, muYn, prime, tpA, pp, pw, pc, pc'] <;>
    norm_num
  · rcases unit_cases A with rfl | rfl <;> cases s <;>
    simp [t1A, lfA, numsN, nodeNumsF, nodeRho, rhoN, muYn, prime, dirtN, inhN, dirtON, tpA, pp,
      pw] <;> norm_num

/-- The numbers of the root block (exact). -/
theorem numsA_eval :
    (numsN tA).1 false = 13587 / 48950 ∧ (numsN tA).1 true = 421859 / 1174800 ∧
    (numsN tA).2 false {()} = 30143 / 1566400 ∧ (numsN tA).2 true {()} = 153 / 3916 := by
  have pw : (({()} : Finset Unit)).powerset = {∅, {()}} := by decide
  have pc : powersetCard 1 (univ : Finset Unit) = {{()}} := by decide
  have pc' : powersetCard 1 ({()} : Finset Unit) = {{()}} := by decide
  have e : numsN tA = nodeNumsF tpA false (numsN t1A) (numsN t1A) := rfl
  rw [e, nums_t1A]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [nodeNumsF, nodeRho, rhoN, junkN, muYn, prime, dirtN, inhN, dirtON, tpA, pp, pw, pc, pc'] <;>
  norm_num

theorem admA : AdmN tA := by
  have pw : (({()} : Finset Unit)).powerset = {∅, {()}} := by decide
  have pc : powersetCard 1 (univ : Finset Unit) = {{()}} := by decide
  have pc' : powersetCard 1 ({()} : Finset Unit) = {{()}} := by decide
  have leaf : AdmN lfA := ⟨fun _ => pp_nonneg, fun _ A => pow_nonneg pp_nonneg _⟩
  refine ⟨⟨leaf, leaf, pp_nonneg, fun _ => pp_nonneg, le_rfl, ?_⟩,
    ⟨leaf, leaf, pp_nonneg, fun _ => pp_nonneg, le_rfl, ?_⟩, pp_nonneg, fun _ => pp_nonneg,
    le_rfl, ?_⟩ <;>
  simp [tA, lfA, numsN, nodeNumsF, nodeRho, rhoN, junkN, muYn, prime, dirtN, inhN, dirtON,
    tpA, pp, pw, pc] <;> norm_num

/-- (a) The disjoint-source tree theorem applies to the depth-2 instance: the root block has,
in both sectors, the contract with the numbers of `numsA_eval`. -/
theorem instanceA (s : Bool) :
    Contract wA (srcN phA tA []) ((blkN phA tA []).1 s) ((blkN phA tA []).2 s)
      ((numsN tA).1 s) ((numsN tA).2 s) :=
  tree_contract_node_addr (fun _ => pp_nonneg) phA hbaseA tA [] admA good_tA s

/-- nonempty junk and dirt at the leaves and the steps -/
theorem nonemptyA :
    ({AtA.lj false false false} : Finset AtA) ∈ phA.leafJ [(false, 0), (false, 0)] false ∧
    ({AtA.ld true false true} : Finset AtA) ∈ phA.leafD [(false, 0), (true, 0)] true () ∧
    ({AtA.st none} : Finset AtA) ∈ phA.Mc [] 0 () := by
  refine ⟨?_, ?_, ?_⟩
  · simp [phA]
  · simp [phA]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, AtA.st none, ?_, Finset.mem_singleton_self _⟩
    show AtA.st none ∈ stA (nposA none) 0
    rw [stA_npos]; exact Finset.mem_singleton_self _

/-! ## (b) One attempt with genuinely shared sources -/

/-- atoms: survivor old dirt `ao`, survivor latest-step source `al`, survivor junk `aj`,
partner dirt `bd`, partner junk `bj`, fresh dirt of this step `sf` -/
inductive AtB where
  | ao | al | aj | bd | bj | sf
  deriving DecidableEq, Fintype

noncomputable def wB : AtB → ℝ := fun _ => pp

/-- The partner-side step dirt `Mc` is caused by `al`, the survivor's latest-step source: the
partner's side SHARES the survivor's latest step at the same coordinate. -/
noncomputable def dB : Shared.ShData AtB Unit where
  TA := {.ao, .aj}
  SB := {.bd, .bj}
  SrcL := fun _ => {.al}
  Src := fun _ => {.sf}
  U := fun A => {.bd, .bj} ∪ A.biUnion (fun _ => {.al})
  JA := univ.filter (fun F => AtB.aj ∈ F)
  JB := univ.filter (fun F => AtB.bj ∈ F)
  DAo := fun _ => univ.filter (fun F => AtB.ao ∈ F)
  DAl := fun _ => univ.filter (fun F => AtB.al ∈ F)
  DB := fun _ => univ.filter (fun F => AtB.bd ∈ F)
  Mc := fun _ => univ.filter (fun F => AtB.al ∈ F)
  f := fun _ => univ.filter (fun F => AtB.sf ∈ F)
  EJA := {{.aj}}
  EJB := {{.bj}}
  EAL := fun A A' => {(if A = ∅ then ∅ else {.ao}) ∪ (if A' = ∅ then ∅ else {.al})}
  EY := fun _ => {{.bd}, {.al}}
  Ef := fun _ => {{.sf}}
  piA := pp
  piB := pp
  qg := pp
  muAL := fun A A' => pp ^ (A.card + A'.card)
  muY := fun _ => 2 * pp

lemma unit_biUnion {β : Type*} [DecidableEq β] (A : Finset Unit) (hA : A.Nonempty)
    (g : Unit → Finset β) : A.biUnion g = g () := by
  rw [unit_ne hA]; simp

theorem validB : dB.Valid wB := by
  have hwt1 : ∀ x : AtB, weight wB {{x}} = pp := fun x => by simp [weight, wpow, wB]
  refine
    { JA_cov := fun F hF => ⟨{.aj}, by simp [dB], by simpa [dB] using hF⟩
      JA_sub := fun G hG => by simp [dB] at hG; subst hG; simp [dB]
      JA_wt := by simp [dB, hwt1]
      JB_cov := fun F hF => ⟨{.bj}, by simp [dB], by simpa [dB] using hF⟩
      JB_sub := fun G hG => by simp [dB] at hG; subst hG; simp [dB]
      JB_wt := by simp [dB, hwt1]
      AL_cov := ?_
      AL_sub := ?_
      AL_wt := ?_
      Y_cov := ?_
      Y_sub := ?_
      Y_wt := ?_
      f_cov := ?_
      f_sub := ?_
      f_wt := ?_
      dTU := ?_
      dUL := ?_
      dUS := ?_
      SB_U := fun A => Finset.subset_union_left
      U_mono := fun A A' h => Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.biUnion_subset_biUnion_of_subset_left _ h)
      dTS := fun c => by simp [dB]
      dLS := fun c c' => by simp [dB] }
  · intro A A' hd hn F hF
    obtain ⟨-, h1, h2⟩ := Shared.mem_jointEv.mp hF
    refine ⟨_, Finset.mem_singleton_self _, Finset.union_subset ?_ ?_⟩
    · split_ifs with h0
      · exact Finset.empty_subset _
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have := h1 c hc
        simp only [dB, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact Finset.singleton_subset_iff.mpr this
    · split_ifs with h0
      · exact Finset.empty_subset _
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have := h2 c hc
        simp only [dB, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact Finset.singleton_subset_iff.mpr this
  · intro A A' hd hn G hG
    simp only [dB, Finset.mem_singleton] at hG
    subst hG
    refine Finset.union_subset ?_ ?_
    · split_ifs
      · exact Finset.empty_subset _
      · simp [dB]
    · split_ifs with h0
      · exact Finset.empty_subset _
      · rw [unit_biUnion A' (Finset.nonempty_iff_ne_empty.mpr h0)]; simp [dB]
  · intro A A' hd hn
    rcases unit_cases A with rfl | rfl <;> rcases unit_cases A' with rfl | rfl
    · simp at hn
    · simp [dB, weight, wpow, wB]
    · simp [dB, weight, wpow, wB]
    · simp at hd
  · intro A hA F hF
    obtain ⟨-, h⟩ := mem_momEv.mp hF
    obtain ⟨c, hc⟩ := hA
    have := h c hc
    simp only [dB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rcases this with h' | h'
    · exact ⟨{.bd}, by simp [dB], Finset.singleton_subset_iff.mpr h'⟩
    · exact ⟨{.al}, by simp [dB], Finset.singleton_subset_iff.mpr h'⟩
  · intro A hA G hG
    simp only [dB, Finset.mem_insert, Finset.mem_singleton] at hG
    rw [show dB.U A = {AtB.bd, AtB.bj} ∪ A.biUnion (fun _ => {AtB.al}) from rfl,
      unit_biUnion A hA]
    rcases hG with rfl | rfl <;> simp
  · intro A hA
    simp [dB, weight, wpow, wB]
    linarith
  · intro A hA F hF
    obtain ⟨-, h⟩ := mem_momEv.mp hF
    obtain ⟨c, hc⟩ := hA
    have := h c hc
    simp only [dB, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨{.sf}, by simp [dB], Finset.singleton_subset_iff.mpr this⟩
  · intro A hA G hG
    simp only [dB, Finset.mem_singleton] at hG
    subst hG
    show {AtB.sf} ⊆ A.biUnion (fun _ => {AtB.sf})
    rw [unit_biUnion A hA]
  · intro A hA
    rw [unit_ne hA]
    simp [dB, weight, wpow, wB]
  · intro A
    show Disjoint ({AtB.ao, AtB.aj} : Finset AtB) ({AtB.bd, AtB.bj} ∪ A.biUnion (fun _ => {AtB.al}))
    rcases unit_cases A with rfl | rfl <;> decide
  · intro A A' hd
    show Disjoint ({AtB.bd, AtB.bj} ∪ A.biUnion (fun _ => {AtB.al})) (A'.biUnion (fun _ => {AtB.al}))
    rcases unit_cases A with rfl | rfl <;> rcases unit_cases A' with rfl | rfl
    · decide
    · decide
    · decide
    · simp at hd
  · intro A A' hd
    show Disjoint ({AtB.bd, AtB.bj} ∪ A.biUnion (fun _ => {AtB.al})) (A'.biUnion (fun _ => {AtB.sf}))
    rcases unit_cases A with rfl | rfl <;> rcases unit_cases A' with rfl | rfl <;> decide

/-- (b) the one-attempt theorem applies; its junk and dirt bounds are evaluated exactly:
junk `≤ p² + 4p = 401/10000`, dirt on the (single) coordinate `≤ 2p + 5p² = 41/2000`. -/
theorem instanceB {P : Finset AtB → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P wB) :
    Pr P (dB.ev.Jout 1) ≤ 401 / 10000 ∧
    Pr P (momEv (dB.ev.Jout 1) dB.ev.Dout {()}) ≤ 41 / 2000 := by
  have pw : (({()} : Finset Unit)).powerset = {∅, {()}} := by decide
  have pc : powersetCard 1 (univ : Finset Unit) = {{()}} := by decide
  have pc' : powersetCard 1 ({()} : Finset Unit) = {{()}} := by decide
  obtain ⟨⟨-, -, -, -, hJ⟩, hD, -⟩ := Shared.one_attempt hP hLS (fun _ => pp_nonneg) validB 1
  obtain ⟨-, -, -, -, hD1⟩ := hD {()}
  have eJ : dB.junkB 1 = 401 / 10000 := by
    simp [Shared.ShData.junkB, Shared.ShData.muDA, Shared.wholeMu, Shared.prime2, prime, dB, pp,
      pw, pc, pc']
    norm_num
  have eD : dB.dirtB {()} = 41 / 2000 := by
    simp [Shared.ShData.dirtB, Shared.ShData.inh, Shared.ShData.zb, prime, dB, pp, pw]
    norm_num
  exact ⟨hJ.trans eJ.le, hD1.trans eD.le⟩

/-- the sharing is genuine and the events are nonempty -/
theorem sharingB :
    (∃ G ∈ dB.EY {()}, G ⊆ dB.SrcL ()) ∧ ({AtB.al} : Finset AtB) ∈ dB.Mc () ∧
    ({AtB.al} : Finset AtB) ∈ dB.DAl () ∧ ({AtB.aj} : Finset AtB) ∈ dB.JA ∧
    ({AtB.bd} : Finset AtB) ∈ dB.DB () := by
  refine ⟨⟨{.al}, by simp [dB], by simp [dB]⟩, ?_, ?_, ?_, ?_⟩ <;> simp [dB]

/-! ## (c) A tiny two-level program: inner `n = 2`, outer `n = 2`, radius 0 at both levels -/

/-- physical atoms: location `loc e i` of inner decoding event `e` at inner coordinate `i`;
junk atom and dirt atoms of inner ancilla `a` -/
inductive AtC where
  | loc (e : Fin 4) (i : Fin 2)
  | aj (a : Fin 2)
  | ad (a : Fin 2) (i : Fin 2)
  deriving DecidableEq, Fintype

noncomputable def wC : AtC → ℝ := fun _ => pp

/-- inner events `0, 1` (the program's, columns 0 and 1) consume inner ancilla `0`, `1`;
inner events `2, 3` belong to the preparation of the outer ancilla and consume none -/
def ancC (e : Fin 4) : List (Fin 2) := if h : e.val < 2 then [⟨e.val, h⟩] else []
def LocC (e : Fin 4) (i : Fin 2) : Finset AtC := {AtC.loc e i}
def DatA (a : Fin 2) (i : Fin 2) : Finset AtC := {AtC.ad a i}
def R1C (a : Fin 2) : Finset AtC := {AtC.aj a} ∪ univ.biUnion (DatA a)
noncomputable def mu1C (a : Fin 2) : Finset (Fin 2) → ℝ := Closure.locMu wC (DatA a)
noncomputable def vC (e : Fin 4) : ℝ := Closure.coneW wC (LocC e) (ancC e) (fun _ => pp) mu1C 0
/-- the outer ancilla is dirty at column 0 when inner event 3 is bad -/
def DatC (c : Fin 2) : Finset (Fin 4) := if c = 0 then {3} else ∅
/-- the inner event of column `c` in the cone of the outer event -/
def innerC (_ : Unit) (c : Fin 2) : Finset (Fin 4) := univ.filter (fun e => e.val = c.val)

noncomputable def XC : Closure.TwoLevel AtC (Fin 2) (Fin 2) (Fin 4) (Fin 2) Unit Unit where
  R1 := R1C
  J1 := fun a => univ.filter (fun F => AtC.aj a ∈ F)
  D1 := fun a => Closure.locD (DatA a)
  pi1 := fun _ => pp
  mu1 := mu1C
  Loc1 := LocC
  anc1 := ancC
  Fail := fun e => univ.filter (fun F => AtC.loc e 0 ∈ F)
  t1 := 0
  R2 := fun _ => {2, 3}
  J2 := fun _ => univ.filter (fun Y => (2 : Fin 4) ∈ Y)
  D2 := fun _ => Closure.locD DatC
  pi2 := fun _ => vC 2
  mu2 := fun _ => Closure.locMu vC DatC
  inner2 := innerC
  anc2 := fun _ => [()]
  Exc := fun _ => univ.filter (fun F => AtC.loc 0 0 ∈ F)
  t2 := 0
  del2 := {()}

/-- a contract with one junk atom and a location process for the dirt -/
lemma junk_loc_contract {S C : Type*} [DecidableEq S] [Fintype S] [DecidableEq C] [Fintype C]
    {w : S → ℝ} {T : Finset S} {J : Finset (Finset S)} {j : S} (hj : j ∈ T)
    (hJ : ∀ F ∈ J, j ∈ F) {Dat : C → Finset S}
    (hDat : ∀ c c', c ≠ c' → Disjoint (Dat c) (Dat c')) (hsub : univ.biUnion Dat ⊆ T) :
    Contract w T J (Closure.locD Dat) (w j) (Closure.locMu w Dat) := by
  have hL := Closure.loc_contract (w := w) hDat
  refine ⟨⟨{{j}}, fun F hF => ⟨{j}, Finset.mem_singleton_self _,
      Finset.singleton_subset_iff.mpr (hJ F hF)⟩,
    fun G hG => by rw [Finset.mem_singleton.mp hG]; exact Finset.singleton_subset_iff.mpr hj,
    by simp [weight, wpow]⟩, fun A hA => ?_⟩
  obtain ⟨E, c, sE, wE⟩ := hL.2 A hA
  exact ⟨E, covered_mono (momEv_anti (Finset.empty_subset J)) c,
    fun G hG => (sE G hG).trans hsub, wE⟩

lemma vC_nonneg (e : Fin 4) : 0 ≤ vC e :=
  Closure.coneW_nonneg (fun _ => pp_nonneg) _ _ (fun _ => pp_nonneg)
    (fun _ A => Closure.locMu_nonneg (fun _ => pp_nonneg) _ A) 0

lemma ancC_lt {e : Fin 4} {a : Fin 2} (h : a ∈ ancC e) : e.val < 2 ∧ a.val = e.val := by
  unfold ancC at h
  split_ifs at h with h0
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨h0, rfl⟩
  · simp at h

/-- owner of a physical atom: the inner decoding event whose cone contains it -/
def ownC : AtC → ℕ
  | .loc e _ => e.val
  | .aj a => a.val
  | .ad a _ => a.val

lemma mem_RegE {e : Fin 4} {x : AtC} (h : x ∈ XC.RegE e) : ownC x = e.val := by
  simp only [Closure.TwoLevel.RegE, XC, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, LocC, Finset.mem_singleton, List.mem_toFinset, R1C, DatA] at h
  rcases h with ⟨i, rfl⟩ | ⟨a, ha, h | ⟨i, rfl⟩⟩
  · rfl
  · subst h; exact (ancC_lt ha).2
  · exact (ancC_lt ha).2

section Gen

variable {S I Cc ι Q1 Q2 Ω : Type*} [DecidableEq S] [Fintype S] [DecidableEq I] [Fintype I]
  [DecidableEq Cc] [Fintype Cc] [DecidableEq ι] [Fintype ι] [DecidableEq Q1] [DecidableEq Q2]
  [Fintype Ω]

/-- (generic, so that the decidability instances are those of `Closure`) -/
lemma dirt_pos {C Q : Type*} [DecidableEq C] [Fintype C] [DecidableEq Q] {Loc : C → Finset S}
    {anc : List Q} {D : Q → C → Finset (Finset S)} {F : Finset S} {c : C}
    (h : ∃ s ∈ Loc c, s ∈ F) : 0 < (Closure.dirtSet Loc anc D F).card :=
  Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩⟩

lemma col_pos (X : Closure.TwoLevel S I Cc ι Q1 Q2 Ω) (o : Ω) (F : Finset S) (c : Cc)
    (h : (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨ ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
      ∃ b ∈ X.anc2 o, X.pat F ∈ X.D2 b c) :
    0 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨ ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
      ∃ b ∈ X.anc2 o, X.pat F ∈ X.D2 b c)).card :=
  Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

end Gen

theorem hypC : XC.Hyp wC := by
  have hv : ∀ e, 0 ≤ XC.v wC e := vC_nonneg
  refine
    { w_nonneg := fun _ => pp_nonneg
      A1_contract := fun a => junk_loc_contract (j := AtC.aj a) (by simp [XC, R1C])
        (fun F hF => (Finset.mem_filter.mp hF).2)
        (fun i i' h => by simp [DatA, h]) (by simp [XC, R1C])
      A1_pi := fun _ => pp_nonneg
      A1_mu := fun a A => Closure.locMu_nonneg (fun _ => pp_nonneg) _ A
      A1_disj := ?_
      E_nodup := fun e => by show (ancC e).Nodup; unfold ancC; split_ifs <;> simp
      E_loc := fun e i i' h => by simp [XC, LocC, h]
      E_locanc := fun e a _ i => by simp [XC, LocC, R1C, DatA]
      E_D1 := ?_
      E_disj := ?_
      B_contract := fun b => junk_loc_contract (w := XC.v wC) (j := (2 : Fin 4)) (by simp [XC])
        (fun F hF => (Finset.mem_filter.mp hF).2) (by decide)
        (by show univ.biUnion DatC ⊆ ({2, 3} : Finset (Fin 4)); decide)
      B_disj := fun a b h => absurd (Subsingleton.elim a b) h
      O_nodup := fun o => by simp [XC]
      O_col := ?_
      O_locanc := ?_
      O_del := fun o b _ => by simp [XC]
      O_D1 := ?_ }
  · intro a b h
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [XC, R1C, DatA, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | ⟨i, rfl⟩ <;> rcases h2 with h2 | ⟨i', h2⟩ <;> simp_all
  · intro e F hF
    exact Or.inr (dirt_pos (c := 0) ⟨AtC.loc e 0, by simp [XC, LocC], (Finset.mem_filter.mp hF).2⟩)
  · intro e e' h
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact h (Fin.ext ((mem_RegE h1).symm.trans (mem_RegE h2)))
  · intro o c c' h
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [XC, innerC, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h (Fin.ext (h1.symm.trans h2))
  · intro o b _ c
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [XC, innerC, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [XC, Finset.mem_insert, Finset.mem_singleton] at h2
    have := c.isLt
    rcases h2 with rfl | rfl <;> simp at h1 <;> omega
  · intro o F hF
    refine Or.inr (col_pos XC o F 0 (Or.inl ⟨0, by simp [XC, innerC], Or.inl ?_⟩))
    simpa [XC] using hF

lemma pc2 : powersetCard 1 (univ : Finset (Fin 2)) = {{0}, {1}} := by decide
lemma ps2 (i : Fin 2) : ({i} : Finset (Fin 2)).powerset = {∅, {i}} := by
  revert i; decide

lemma ancC0 : ancC 0 = [0] := rfl
lemma ancC1 : ancC 1 = [1] := rfl
lemma ancC2 : ancC 2 = [] := rfl
lemma ancC3 : ancC 3 = [] := rfl

lemma vC_eval : vC 0 = 5 * pp ∧ vC 1 = 5 * pp ∧ vC 2 = 2 * pp ∧ vC 3 = 2 * pp := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [vC, Closure.coneW, Closure.coneTail, Closure.multiMu, Closure.procs, Closure.oMu,
    Closure.locMu, ancC0, ancC1, ancC2, ancC3, LocC, mu1C, DatA, wC, prime, pc2, ps2] <;> ring

lemma innerC0 : innerC () 0 = {0} := by decide
lemma innerC1 : innerC () 1 = {1} := by decide

/-- The final bound `U` of the instance: `U = v(2) + (v(0) + v(3)) + v(1) = 14 p = 7/50`. -/
theorem U_eval : XC.U wC = 7 / 50 := by
  obtain ⟨h0, h1, h2, h3⟩ := vC_eval
  show (∑ b ∈ ({()} : Finset Unit), vC 2) +
    ∑ o : Unit, Closure.coneTail vC (innerC o) [()] (fun _ => Closure.locMu vC DatC) 0 = 7 / 50
  simp [Closure.coneTail, Closure.multiMu, Closure.procs, Closure.oMu, Closure.locMu, innerC0,
    innerC1, DatC, prime, pc2, ps2, h0, h1, h2, h3, pp]
  norm_num

/-- (c) the two-level closure theorem applies to the tiny instance: for every local-stochastic
law with weight `p = 1/100` on the 14 physical atoms, the probability that the delivered outer
ancilla is junk or the outer decoding event exceeds radius 0 is at most `7/50`. -/
theorem instanceC {P : Finset AtC → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P wC) :
    Pr P XC.Final ≤ 7 / 50 :=
  (Closure.TwoLevel.closure_pr hP hLS hypC).trans U_eval.le

/-- nonemptiness: the final event, the inner failure events, the inner ancilla junk and dirt,
and the outer ancilla junk and dirt (at level 1) are nonempty -/
theorem nonemptyC :
    ({AtC.loc 0 0} : Finset AtC) ∈ XC.Final ∧ ({AtC.loc 1 0} : Finset AtC) ∈ XC.Fail 1 ∧
    ({AtC.aj 0} : Finset AtC) ∈ XC.J1 0 ∧ ({AtC.ad 1 1} : Finset AtC) ∈ XC.D1 1 1 ∧
    ({2} : Finset (Fin 4)) ∈ XC.J2 () ∧ ({3} : Finset (Fin 4)) ∈ XC.D2 () 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Closure.TwoLevel.Final, XC]
  · simp [XC]
  · simp [XC]
  · simp [XC, Closure.locD, DatA]
  · simp [XC]
  · simp [XC, Closure.locD, DatC]

end NV

#print axioms NV.instanceA
#print axioms NV.numsA_eval
#print axioms NV.nonemptyA
#print axioms NV.validB
#print axioms NV.instanceB
#print axioms NV.sharingB
#print axioms NV.hypC
#print axioms NV.U_eval
#print axioms NV.instanceC
#print axioms NV.nonemptyC

end FTQC
