/-
Stage 9, part 3: the outer level. The outer split of the logical values of the frames
(`L(fr) = osm + ofr`), the outer invariant, the outer cone theorem T3 (which literally
discharges `O_D1` of `TwoLevelC.Hyp`), the gauge cone and the honest consequence for an output
block: the hierarchical decoding (inner decoder per column, then `L`, then the outer decoder)
of an output block has logical error zero unless an outer event exceeds or a delivered outer
reading of the gauge cone is junk; with the closure theorem this is a probability bound.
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
import FTQC.Circuit.Pattern
import FTQC.Circuit.ConeSem

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace ConeSem

namespace Model

variable {S I Cc R1 : Type*} {B : Type} [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype Cc] [DecidableEq Cc] [DecidableEq R1] [DecidableEq B]

variable (M : Model S I Cc R1 B) (Q : Split S I Cc R1) [Fintype S]

/-! ### The outer split -/

/-- the seen inner pattern decoded: logical value = logical value of the frame part plus the
logical value of the failure term -/
lemma lbit_seen (F : Finset S) (k : ℕ) (op : Op B) (c : Cc) :
    (M.code op.sec).lbit (M.seen F k (M.run F k) op c) =
      (M.code op.sec).L (M.frE Q F k (M.split Q F k) op c) +
      (M.code op.sec).L (M.ftm Q F k (M.run F k) (M.split Q F k) op c) := by
  unfold Code.lbit; rw [M.seen_dec Q F k op c, map_add]

/-- **The outer split**: the logical value of every inner frame is outer small + outer frame. -/
theorem invB (F : Finset S) : ∀ n b s c,
    (M.code s).L ((M.split Q F n).fr b s c) = (M.split Q F n).osm b s c + (M.split Q F n).ofr b s c := by
  intro n
  induction n with
  | zero => intro b s c; simp [split]
  | succ n ih =>
    intro b' s c
    cases hop : M.prog[n]? with
    | none => rw [M.split_none Q hop]; exact ih b' s c
    | some op =>
      have h2 := congrFun (congrFun (congrFun (M.T2 Q F n op hop) b') s) c
      simp only [frL] at h2
      rw [h2, M.split_some Q hop]
      cases op with
      | new b => simp only [lstep, sstep, frL]; split_ifs <;> simp [ih]
      | new2 b =>
        simp only [lstep, sstep, frL]; split_ifs
        · simp only [yC, Pi.add_apply]; c2
        · exact ih b' s c
      | cx c0 t =>
        simp only [lstep, sstep, frL, Pi.add_apply]
        split_ifs <;> simp only [ih, Pi.zero_apply] <;> c2
      | idle b => simp only [lstep, sstep, frL]; exact ih b' s c
      | ec s0 b =>
        simp only [lstep, sstep, frL]; split_ifs with hb hs
        · rw [hb]; simp only [Pi.add_apply, ih]; c2
        · rw [hb]; simp only [Pi.add_apply, ih]; c2
        · exact ih b' s c
      | ec2 s0 b =>
        simp only [lstep, sstep, frL]; split_ifs with hb hs
        · rw [hs]
          have hy : M.yo F n (M.run F n) (.ec2 s0 b) c = M.Yv Q F (n, s0) c +
              (M.code s0).L ((M.split Q F n).fr b s0 c) +
              (M.code s0).L (M.ftm Q F n (M.run F n) (M.split Q F n) (.ec2 s0 b) c) := by
            have h := M.lbit_seen Q F n (.ec2 s0 b) c
            simp only [Op.sec, frE, map_add] at h
            exact h
          simp only [Pi.add_apply, yC, hy]; c2
        · simp only [Pi.add_apply, yC, ih]; c2
        · exact ih b' s c
      | meas s0 b => simp only [lstep, sstep, frL]; exact ih b' s c
      | out s0 b => simp only [lstep, sstep, frL]; exact ih b' s c

/-- **The seen outer pattern splits** into outer small and outer frame parts. -/
theorem yo_split (F : Finset S) (k : ℕ) (op : Op B) (hev : op.isOEv = true) :
    M.yo F k (M.run F k) op =
      M.osmE Q F k (M.run F k) (M.split Q F k) op + M.ofrE Q F k (M.split Q F k) op := by
  funext c
  have h := M.lbit_seen Q F k op c
  simp only [yo]
  rw [h]
  cases op with
  | ec2 s b =>
    simp only [Op.sec, frE, osmE, ofrE, Pi.add_apply, yC, Yv, map_add, M.invB Q F k b s c]; c2
  | meas s b => simp only [Op.sec, frE, osmE, ofrE, Pi.add_apply, M.invB Q F k b s c]; c2
  | out s b => simp only [Op.sec, frE, osmE, ofrE, Pi.add_apply, M.invB Q F k b s c]; c2
  | new b => simp [Op.isOEv] at hev
  | new2 b => simp [Op.isOEv] at hev
  | cx c0 t => simp [Op.isOEv] at hev
  | idle b => simp [Op.isOEv] at hev
  | ec s b => simp [Op.isOEv] at hev

lemma z2_eq_of_add {a b : Cc → ZMod 2} (h : a + b = 0) : a = b := by
  have : a = a + (b + b) := by rw [pi_add_self, add_zero]
  rw [this, ← add_assoc, h, zero_add]

/-! ### The outer invariant -/

/-- column `c` is dirty for the outer cone `OK` (with current inner cone `K`): an inner event of
the cone fails at `c` or has a junk reading at `c`, an outer reading of the cone is dirty at
`c`, or a reading of the current inner cone is junk at `c` -/
def ODty (F : Finset S) (OK : OCone) (K : ICone) (c : Cc) : Prop :=
  (∃ e ∈ OK.evs, F ∈ M.Fail Q e c ∨ ∃ a ∈ M.Ac (ecOf M.prog e) c, F ∈ M.J1 a) ∨
  (∃ q ∈ OK.rds, F ∈ M.D2 q c) ∨ (∃ a ∈ M.Ac K c, F ∈ M.J1 a)

/-- the outer invariant -/
def InvO (F : Finset S) (n : ℕ) : Prop :=
  ∀ b s, (∀ q ∈ (ocones M.prog n b s).rds, F ∉ M.J2 q) →
    (M.split Q F n).ofr b s ∈ (M.code2 s).Nrm ∧
    ∀ c, (M.split Q F n).osm b s c ≠ 0 →
      M.ODty Q F (ocones M.prog n b s) (cones M.prog n b s) c

/-- static well-formedness needed at the outer level: a reading whose frame flows into a block
in a sector (both sectors of an inner `new`; the other sector of an inner EC) has a
stabilizer-type contract there -/
structure WF : Prop where
  new_stb : ∀ k b, M.prog[k]? = some (.new b) → ∀ c s, M.stb1 (M.rd k c, s) = true
  ec_stb : ∀ k s0 b, M.prog[k]? = some (.ec s0 b) → ∀ c s, s ≠ s0 → M.stb1 (M.rd k c, s) = true

variable {M Q}

lemma ODty_mono {F : Finset S} {OK OK' : OCone} {K K' : ICone} {c : Cc}
    (he : ∀ e ∈ OK.evs, e ∈ OK'.evs) (hr : ∀ q ∈ OK.rds, q ∈ OK'.rds)
    (ha : ∀ a ∈ M.Ac K c, a ∈ M.Ac K' c) (h : M.ODty Q F OK K c) : M.ODty Q F OK' K' c := by
  rcases h with ⟨e, hE, h⟩ | ⟨q, hq, h⟩ | ⟨a, hA, h⟩
  · exact Or.inl ⟨e, he e hE, h⟩
  · exact Or.inr (Or.inl ⟨q, hr q hq, h⟩)
  · exact Or.inr (Or.inr ⟨a, ha a hA, h⟩)

/-- an inner sink event `e` of the new outer cone absorbs the junk clause of the old inner
cone -/
lemma ODty_sink {F : Finset S} {OK OK' : OCone} {K K' : ICone} {c : Cc} {e : ℕ}
    (hE : e ∈ OK'.evs) (he : ∀ e ∈ OK.evs, e ∈ OK'.evs) (hr : ∀ q ∈ OK.rds, q ∈ OK'.rds)
    (ha : ∀ a ∈ M.Ac K c, a ∈ M.Ac (ecOf M.prog e) c) (h : M.ODty Q F OK K c) :
    M.ODty Q F OK' K' c := by
  rcases h with ⟨e', hE', h⟩ | ⟨q, hq, h⟩ | ⟨a, hA, h⟩
  · exact Or.inl ⟨e', he e' hE', h⟩
  · exact Or.inr (Or.inl ⟨q, hr q hq, h⟩)
  · exact Or.inl ⟨e, hE, Or.inr ⟨a, ha a hA, h⟩⟩

lemma Ac_l {K K' : ICone} {c : Cc} : ∀ a ∈ M.Ac K c, a ∈ M.Ac (K.app K') c :=
  fun _ h => mem_Ac_app.mpr (Or.inl h)
lemma Ac_r {K K' : ICone} {c : Cc} : ∀ a ∈ M.Ac K' c, a ∈ M.Ac (K.app K') c :=
  fun _ h => mem_Ac_app.mpr (Or.inr h)
lemma Ac_ite {p : Prop} [Decidable p] (hp : p) {K : ICone} {c : Cc} :
    ∀ a ∈ M.Ac K c, a ∈ M.Ac (if p then K else .nil) c := by
  rw [if_pos hp]; exact fun _ h => h
lemma Ac_trans {K K' K'' : ICone} {c : Cc} (h1 : ∀ a ∈ M.Ac K c, a ∈ M.Ac K' c)
    (h2 : ∀ a ∈ M.Ac K' c, a ∈ M.Ac K'' c) : ∀ a ∈ M.Ac K c, a ∈ M.Ac K'' c :=
  fun a h => h2 a (h1 a h)

lemma L_ne_junk (hQ : M.Valid Q) {F : Finset S} {r : R1 × Bool} (hs : M.stb1 r = true)
    (h : (M.code r.2).L (M.aC Q F r) ≠ 0) : F ∈ M.J1 r := by
  by_contra hJ
  exact h ((M.code r.2).L_stb (hQ.c1_stb r F hJ hs))

lemma fail_of_ftm {F : Finset S} {k : ℕ} {op : Op B} (hop : M.prog[k]? = some op)
    (hev : op.isEv = true) {c : Cc}
    (h : (M.code op.sec).L (M.ftm Q F k (M.run F k) (M.split Q F k) op c) ≠ 0) :
    F ∈ M.Fail Q k c := by
  rw [mem_Fail]
  simp only [ftmAt, hop, hev, if_true]
  intro h0
  rw [h0, map_zero] at h
  exact h rfl

variable (M Q) in
theorem invO (hQ : M.Valid Q) (hW : M.WF) (F : Finset S) : ∀ n, M.InvO Q F n := by
  intro n
  induction n with
  | zero =>
    intro b s _
    exact ⟨by simp [split, AddSubgroup.zero_mem], fun c hc => by simp [split] at hc⟩
  | succ n ih =>
    intro b' s hJ2
    cases hop : M.prog[n]? with
    | none =>
      rw [ocones_none hop] at hJ2 ⊢; rw [cones_none hop, M.split_none Q hop]
      exact ih b' s hJ2
    | some op =>
      rw [ocones_some hop] at hJ2 ⊢; rw [cones_some hop, M.split_some Q hop]
      cases op with
      | new b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        split_ifs at hJ2 ⊢ with hb
        · refine ⟨AddSubgroup.zero_mem _, fun c hc => Or.inr (Or.inr ⟨(M.rd n c, s), ?_, ?_⟩)⟩
          · exact Ac_slot (q := (n, s)) (by simp)
          · exact L_ne_junk hQ (hW.new_stb n b hop c s) hc
        · exact ih b' s hJ2
      | new2 b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        split_ifs at hJ2 ⊢ with hb
        · have hq : F ∉ M.J2 (n, s) := hJ2 _ (by simp)
          exact ⟨hQ.o_nrm _ _ hq, fun c hc => Or.inr (Or.inl ⟨(n, s), by simp,
            hQ.o_dirt _ _ _ hq hc⟩)⟩
        · exact ih b' s hJ2
      | cx c0 t =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        have hJ0 : ∀ q ∈ (ocones M.prog n b' s).rds, F ∉ M.J2 q :=
          fun q hq => hJ2 q (by simp [OCone.app, hq])
        have hJ1 : (b' = t ∧ s = false) → ∀ q ∈ (ocones M.prog n c0 false).rds, F ∉ M.J2 q :=
          fun hp q hq => hJ2 q (by simp [OCone.app, if_pos hp, hq])
        have hJ3 : (b' = c0 ∧ s = true) → ∀ q ∈ (ocones M.prog n t true).rds, F ∉ M.J2 q :=
          fun hp q hq => hJ2 q (by simp [OCone.app, if_pos hp, hq])
        refine ⟨add_mem (add_mem (ih b' s hJ0).1 (ite_mem fun hp => ?_)) (ite_mem fun hp => ?_),
          fun c hc => ?_⟩
        · rw [hp.2]; exact (ih c0 false (hJ1 hp)).1
        · rw [hp.2]; exact (ih t true (hJ3 hp)).1
        · rcases add_ne_zero_or hc with hc | hc2
          rcases add_ne_zero_or hc with hc0 | hc1
          · exact ODty_mono (fun e he => by simp [OCone.app, he]) (fun q hq => by
              simp [OCone.app, hq]) (Ac_trans Ac_l (Ac_trans Ac_l Ac_l))
              ((ih b' s hJ0).2 c hc0)
          · obtain ⟨hp, hv⟩ := ite_ne hc1
            exact ODty_mono (fun e he => by simp [OCone.app, if_pos hp, he]) (fun q hq => by
              simp [OCone.app, if_pos hp, hq])
              (Ac_trans (Ac_ite hp) (Ac_trans Ac_r (Ac_trans Ac_l Ac_l)))
              ((ih c0 false (hJ1 hp)).2 c hv)
          · obtain ⟨hp, hv⟩ := ite_ne hc2
            exact ODty_mono (fun e he => by simp [OCone.app, if_pos hp, he]) (fun q hq => by
              simp [OCone.app, if_pos hp, hq])
              (Ac_trans (Ac_ite hp) (Ac_trans Ac_r Ac_l))
              ((ih t true (hJ3 hp)).2 c hv)
      | idle b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        exact ⟨(ih b' s hJ2).1, fun c hc => ODty_mono (fun e h => h) (fun q h => h) Ac_l
          ((ih b' s hJ2).2 c hc)⟩
      | ec s0 b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        split_ifs at hJ2 ⊢ with hb hs
        · have hJ0 : ∀ q ∈ (ocones M.prog n b s).rds, F ∉ M.J2 q :=
            fun q hq => hJ2 q (by simp [OCone.app, hq])
          refine ⟨by rw [hb]; exact (ih b s hJ0).1, fun c hc => ?_⟩
          rcases add_ne_zero_or hc with hc1 | hc2
          · refine ODty_sink (e := n) (by simp [OCone.app]) (fun e he => by
              simp [OCone.app, he]) (fun q hq => by simp [OCone.app, hq]) ?_ ((ih b s hJ0).2 c hc1)
            rw [ecOf_some hop]; simp only [econe]; rw [hs]; exact Ac_l
          · refine Or.inl ⟨n, by simp [OCone.app], Or.inl ?_⟩
            rw [hs] at hc2
            exact fail_of_ftm hop rfl hc2
        · refine ⟨by rw [hb]; exact (ih b s hJ2).1, fun c hc => ?_⟩
          rcases add_ne_zero_or hc with hc1 | hc2
          · exact ODty_mono (fun e h => h) (fun q h => h) Ac_l ((ih b s hJ2).2 c hc1)
          · refine Or.inr (Or.inr ⟨(M.rd n c, s), Ac_r _ (Ac_slot (q := (n, s)) (by simp)), ?_⟩)
            exact L_ne_junk hQ (hW.ec_stb n s0 b hop c s hs) hc2
        · exact ih b' s hJ2
      | ec2 s0 b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢
        split_ifs at hJ2 ⊢ with hb hs
        · have hq : F ∉ M.J2 (n, s) := hJ2 _ (by simp)
          refine ⟨add_mem ((M.code2 s).d1 _) (hQ.o_nrm _ _ hq), fun c hc => ?_⟩
          rcases add_ne_zero_or hc with hc1 | hc2
          · exact Or.inr (Or.inl ⟨(n, s), by simp, hQ.o_dirt _ _ _ hq hc1⟩)
          · refine Or.inl ⟨n, by simp, Or.inl ?_⟩
            rw [hs] at hc2
            exact fail_of_ftm hop rfl hc2
        · have hJ0 : ∀ q ∈ (ocones M.prog n b s).rds, F ∉ M.J2 q :=
            fun q hq => hJ2 q (by simp [OCone.app, hq])
          have hq : F ∉ M.J2 (n, s) := hJ2 _ (by simp [OCone.app])
          refine ⟨add_mem (ih b s hJ0).1 (hQ.o_nrm _ _ hq), fun c hc => ?_⟩
          rcases add_ne_zero_or hc with hc1 | hc2
          · exact ODty_mono (fun e he => by simp [OCone.app, he]) (fun q hq => by
              simp [OCone.app, hq]) Ac_l ((ih b s hJ0).2 c hc1)
          · exact Or.inr (Or.inl ⟨(n, s), by simp [OCone.app], hQ.o_dirt _ _ _ hq hc2⟩)
        · exact ih b' s hJ2
      | meas s0 b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢; exact ih b' s hJ2
      | out s0 b =>
        simp only [ostep, cstep, sstep] at hJ2 ⊢; exact ih b' s hJ2

/-! ### T3: the outer cone theorem -/

variable (M Q)

/-- the set of dirty columns of outer event `k`, in the form of `O_D1` -/
def odirt (F : Finset S) (k : ℕ) : Finset Cc :=
  univ.filter (fun c => (∃ e ∈ ((oecOf M.prog k).evs.map (fun e => (e, c))).toFinset,
      F ∈ M.Fail Q e.1 e.2 ∨ ∃ a ∈ M.Ac (ecOf M.prog e.1) e.2, F ∈ M.J1 a) ∨
    ∃ q ∈ (oecOf M.prog k).rds, F ∈ M.D2 q c)

lemma mem_odirt {F : Finset S} {k : ℕ} {c : Cc} {e : ℕ} (he : e ∈ (oecOf M.prog k).evs)
    (h : F ∈ M.Fail Q e c ∨ ∃ a ∈ M.Ac (ecOf M.prog e) c, F ∈ M.J1 a) :
    c ∈ M.odirt Q F k := by
  unfold odirt
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Or.inl ⟨(e, c), by simp [he], h⟩⟩

lemma mem_odirt2 {F : Finset S} {k : ℕ} {c : Cc} {q : ℕ × Bool}
    (hq : q ∈ (oecOf M.prog k).rds) (h : F ∈ M.D2 q c) : c ∈ M.odirt Q F k := by
  unfold odirt
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Or.inr ⟨q, hq, h⟩⟩

/-- At an outer event with no junk outer reading in its cone, the outer frame part is in the
outer `Nrm` and the outer small part is supported on the dirty columns. -/
theorem oevent_good (hQ : M.Valid Q) (hW : M.WF) (F : Finset S) (k : ℕ) (op : Op B)
    (hop : M.prog[k]? = some op) (hev : op.isOEv = true)
    (hJ : ∀ q ∈ (oecOf M.prog k).rds, F ∉ M.J2 q) :
    M.ofrE Q F k (M.split Q F k) op ∈ (M.code2 op.sec).Nrm ∧
    ∀ c, M.osmE Q F k (M.run F k) (M.split Q F k) op c ≠ 0 → c ∈ M.odirt Q F k := by
  have hO := M.invO Q hQ hW F k
  rw [oecOf_some hop] at hJ
  cases op with
  | ec2 s b =>
    simp only [oecone] at hJ
    have hJ0 : ∀ q ∈ (ocones M.prog k b s).rds, F ∉ M.J2 q :=
      fun q hq => hJ q (by simp [OCone.app, hq])
    have hq : F ∉ M.J2 (k, s) := hJ _ (by simp [OCone.app])
    simp only [ofrE, osmE, Op.sec]
    refine ⟨add_mem (hQ.o_nrm _ _ hq) (hO b s hJ0).1, fun c hc => ?_⟩
    rcases add_ne_zero_or hc with hc | hc3
    · rcases add_ne_zero_or hc with hc1 | hc2
      · exact M.mem_odirt2 Q (q := (k, s)) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
          (hQ.o_dirt _ _ _ hq hc1)
      · rcases (hO b s hJ0).2 c hc2 with ⟨e, hE, h⟩ | ⟨q, hq', h⟩ | ⟨a, hA, h⟩
        · exact M.mem_odirt Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hE]) h
        · exact M.mem_odirt2 Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hq']) h
        · refine M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
            (Or.inr ⟨a, ?_, h⟩)
          rw [ecOf_some hop]; simp only [econe]; exact Ac_l a hA
    · exact M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
        (Or.inl (fail_of_ftm hop rfl hc3))
  | meas s b =>
    simp only [oecone] at hJ
    have hJ0 : ∀ q ∈ (ocones M.prog k b s).rds, F ∉ M.J2 q :=
      fun q hq => hJ q (by simp [OCone.app, hq])
    simp only [ofrE, osmE, Op.sec]
    refine ⟨(hO b s hJ0).1, fun c hc => ?_⟩
    rcases add_ne_zero_or hc with hc2 | hc3
    · rcases (hO b s hJ0).2 c hc2 with ⟨e, hE, h⟩ | ⟨q, hq', h⟩ | ⟨a, hA, h⟩
      · exact M.mem_odirt Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hE]) h
      · exact M.mem_odirt2 Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hq']) h
      · refine M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
          (Or.inr ⟨a, ?_, h⟩)
        rw [ecOf_some hop]; simp only [econe]; exact Ac_l a hA
    · exact M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
        (Or.inl (fail_of_ftm hop rfl hc3))
  | out s b =>
    simp only [oecone] at hJ
    have hJ0 : ∀ q ∈ (ocones M.prog k b s).rds, F ∉ M.J2 q :=
      fun q hq => hJ q (by simp [OCone.app, hq])
    simp only [ofrE, osmE, Op.sec]
    refine ⟨(hO b s hJ0).1, fun c hc => ?_⟩
    rcases add_ne_zero_or hc with hc2 | hc3
    · rcases (hO b s hJ0).2 c hc2 with ⟨e, hE, h⟩ | ⟨q, hq', h⟩ | ⟨a, hA, h⟩
      · exact M.mem_odirt Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hE]) h
      · exact M.mem_odirt2 Q (by rw [oecOf_some hop]; simp [oecone, OCone.app, hq']) h
      · refine M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
          (Or.inr ⟨a, ?_, h⟩)
        rw [ecOf_some hop]; simp only [econe]; exact hA
    · exact M.mem_odirt Q (e := k) (by rw [oecOf_some hop]; simp [oecone, OCone.app])
        (Or.inl (fail_of_ftm hop rfl hc3))
  | new b => simp [Op.isOEv] at hev
  | new2 b => simp [Op.isOEv] at hev
  | cx c0 t => simp [Op.isOEv] at hev
  | idle b => simp [Op.isOEv] at hev
  | ec s b => simp [Op.isOEv] at hev

/-- **T3 (outer cone theorem).** If the outer decoder of outer event `k` does not return the
outer small part, then an outer reading of its cone is junk, or more than `t2` columns are
dirty: some inner event of the cone fails at that column or has a junk reading there, or an
outer reading of the cone is dirty there. -/
theorem T3 (hQ : M.Valid Q) (hW : M.WF) (k : ℕ) (F : Finset S) (hF : F ∈ M.Exc Q k) :
    (∃ q ∈ (oecOf M.prog k).rds, F ∈ M.J2 q) ∨
      (M.code2 (secAt M.prog k)).t < (M.odirt Q F k).card := by
  have hF' := (M.mem_Exc Q).mp hF
  by_contra hcon
  push Not at hcon
  obtain ⟨hJ, hle⟩ := hcon
  cases hop : M.prog[k]? with
  | none => simp [excAt, hop] at hF'
  | some op =>
    simp only [secAt, hop] at hle
    simp only [excAt, hop] at hF'
    split_ifs at hF' with hev
    · obtain ⟨hfr, hsm⟩ := M.oevent_good Q hQ hW F k op hop hev hJ
      have hy := M.yo_split Q F k op hev
      have hwt : wt (M.osmE Q F k (M.run F k) (M.split Q F k) op) ≤ (M.code2 op.sec).t :=
        le_trans (wt_le_of_sub hsm) hle
      have hdec := (M.code2 op.sec).dec_split hy hfr hwt
      apply hF'
      rw [hdec]
      exact pi_add_self _
    · exact hF' rfl

/-- **T3 discharges `O_D1`.** For a `TwoLevelC` whose inner events are the pairs `(k, c)`, whose
outer readings are the pairs `(k, s)`, whose outer events are given by `oev : Ω → ℕ`, and whose
fields are those of the model (with a common outer radius; reading lists up to membership), the
field `O_D1` of `TwoLevelC.Hyp` / `TreeHypG` holds. -/
theorem O_D1 (hQ : M.Valid Q) (hW : M.WF) {t2 : ℕ} (ht : ∀ s, (M.code2 s).t = t2) {Ω : Type*}
    (X : Columns.TwoLevelC S I Cc (ℕ × Cc) (R1 × Bool) (ℕ × Bool) Ω) (oev : Ω → ℕ)
    (hinner : X.inner2 = fun o c => ((oecOf M.prog (oev o)).evs.map (fun e => (e, c))).toFinset)
    (hanc2 : ∀ o q, q ∈ X.anc2 o ↔ q ∈ (oecOf M.prog (oev o)).rds)
    (hExc : X.Exc = fun o => M.Exc Q (oev o))
    (hanc : ∀ e a, a ∈ X.anc1 e ↔ a ∈ M.Ac (ecOf M.prog e.1) e.2)
    (hFail : X.Fail = fun e => M.Fail Q e.1 e.2) (hJ : X.J1 = M.J1) (hJ2 : X.J2 = M.J2)
    (hD2 : X.D2 = M.D2) (ht2 : X.t2 = t2) :
    ∀ o, ∀ F ∈ X.Exc o, (∃ b ∈ X.anc2 o, F ∈ X.J2 b) ∨
      X.t2 < (univ.filter (fun c => (∃ e ∈ X.inner2 o c, F ∈ X.Fail e ∨
        ∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨ ∃ b ∈ X.anc2 o, F ∈ X.D2 b c)).card := by
  intro o F hF
  rw [hExc] at hF
  have h := M.T3 Q hQ hW (oev o) F hF
  rw [ht] at h
  rw [hinner, hFail, hJ, hJ2, hD2, ht2]
  rcases h with ⟨q, hq, hJq⟩ | h
  · exact Or.inl ⟨q, (hanc2 o q).mpr hq, hJq⟩
  · right
    convert h using 2
    unfold odirt
    apply Finset.filter_congr
    intro c _
    simp only [hanc, hanc2 o]

/-! ### Gauge and the honest consequence for output blocks -/

variable {M Q}

lemma gcones_sec : ∀ n (b : B) s, ∀ q ∈ gcones M.prog n b s, q.2 = s := by
  intro n
  induction n with
  | zero => intro b s q hq; simp [gcones] at hq
  | succ n ih =>
    intro b' s q hq
    cases hop : M.prog[n]? with
    | none => rw [gcones_none hop] at hq; exact ih b' s q hq
    | some op =>
      rw [gcones_some hop] at hq
      cases op with
      | new b =>
        simp only [gstep] at hq
        split_ifs at hq
        · simp at hq
        · exact ih b' s q hq
      | new2 b =>
        simp only [gstep] at hq; split_ifs at hq
        · simp at hq; rw [hq]
        · exact ih b' s q hq
      | cx c0 t =>
        simp only [gstep, List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · exact ih b' s q hq
        · split_ifs at hq with hp
          · rw [hp.2]; exact ih c0 false q hq
          · simp at hq
        · split_ifs at hq with hp
          · rw [hp.2]; exact ih t true q hq
          · simp at hq
      | idle b => exact ih b' s q hq
      | ec s0 b => exact ih b' s q hq
      | ec2 s0 b =>
        simp only [gstep] at hq; split_ifs at hq with hb hs
        · exact ih b s q hq
        · simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact ih b s q hq
          · rw [hq]
        · exact ih b' s q hq
      | meas s0 b => exact ih b' s q hq
      | out s0 b => exact ih b' s q hq

variable (M Q)

/-- **Gauge.** If no outer EC event before `n` exceeds, the outer logical value of every outer
frame is the sum of the outer logical values of the frames of the outer readings of its gauge
cone. -/
theorem gauge (F : Finset S) : ∀ n,
    (∀ k < n, ∀ s b, M.prog[k]? = some (.ec2 s b) → F ∉ M.Exc Q k) →
    ∀ b s, (M.code2 s).L ((M.split Q F n).ofr b s) =
      ((gcones M.prog n b s).map (fun q => (M.code2 s).L (M.yC Q F q))).sum := by
  intro n
  induction n with
  | zero => intro _ b s; simp [split, gcones]
  | succ n ih =>
    intro hX b' s
    have ih' := ih (fun k hk => hX k (Nat.lt_succ_of_lt hk))
    cases hop : M.prog[n]? with
    | none => rw [M.split_none Q hop, gcones_none hop]; exact ih' b' s
    | some op =>
      rw [M.split_some Q hop, gcones_some hop]
      cases op with
      | new b =>
        simp only [sstep, gstep]; split_ifs
        · simp
        · exact ih' b' s
      | new2 b =>
        simp only [sstep, gstep]; split_ifs
        · simp
        · exact ih' b' s
      | cx c0 t =>
        simp only [sstep, gstep, List.map_append, List.sum_append, map_add]
        cases s <;> by_cases h1 : b' = t <;> by_cases h2 : b' = c0 <;>
          simp [h1, h2, ih', map_add] <;> split_ifs <;> simp [ih', map_add]
      | idle b => simp only [sstep, gstep]; exact ih' b' s
      | ec s0 b => simp only [sstep, gstep]; exact ih' b' s
      | ec2 s0 b =>
        simp only [sstep, gstep]
        split_ifs with hb hs
        · rw [hs]
          have hE : F ∉ M.Exc Q n := hX n (Nat.lt_succ_self n) s0 b hop
          rw [mem_Exc, not_not] at hE
          simp only [excAt, hop, Op.isOEv, if_true, Op.sec] at hE
          have hdec := z2_eq_of_add hE
          have hy := M.yo_split Q F n (.ec2 s0 b) rfl
          rw [hdec, hy]
          simp only [osmE, ofrE]
          rw [show Q.oy (n, s0) F + (M.split Q F n).osm b s0 +
              (fun c => (M.code s0).L (M.ftm Q F n (M.run F n) (M.split Q F n) (.ec2 s0 b) c)) +
              (M.yC Q F (n, s0) + (M.split Q F n).ofr b s0) +
              (Q.oy (n, s0) F + (M.split Q F n).osm b s0 +
              (fun c => (M.code s0).L (M.ftm Q F n (M.run F n) (M.split Q F n) (.ec2 s0 b) c))) +
              M.yC Q F (n, s0) = (M.split Q F n).ofr b s0 by c2]
          rw [← hs]; exact ih' b s
        · rw [map_add, ih' b s]; simp
        · exact ih' b' s
      | meas s0 b => simp only [sstep, gstep]; exact ih' b' s
      | out s0 b => simp only [sstep, gstep]; exact ih' b' s

/-- **The output's logical error is the gauge.** Let op `k` be the decoding of block `b` in
sector `s` (`out s b`, or a destructive `meas s b`). If no outer EC event before `k` and not
the event `k` itself exceeds, the hierarchical decoding (inner decoder per column, inner
logical value, outer decoder, outer logical value) of the honest pattern has logical error
equal to the sum of the outer logical values of the frames of the outer readings of the gauge
cone of `(b, s)`. -/
theorem out_logical_eq (F : Finset S) (k : ℕ) (s : Bool) (b : B)
    (hop : M.prog[k]? = some (.out s b) ∨ M.prog[k]? = some (.meas s b))
    (hX : ∀ k' < k, ∀ s' b', M.prog[k']? = some (.ec2 s' b') → F ∉ M.Exc Q k')
    (hXk : F ∉ M.Exc Q k) :
    (M.code2 s).lbit (M.ye F k) =
      ((gcones M.prog k b s).map (fun q => (M.code2 s).L (M.yC Q F q))).sum := by
  have hgauge := M.gauge Q F k hX b s
  rw [mem_Exc, not_not] at hXk
  rcases hop with hop | hop
  · simp only [excAt, hop, Op.isOEv, if_true, Op.sec] at hXk
    have hdec := z2_eq_of_add hXk
    have hy := M.yo_split Q F k (.out s b) rfl
    simp only [ye, hop, Code.lbit]
    simp only [Op.sec] at hdec hy
    rw [hdec, hy]
    simp only [osmE, ofrE]
    rw [show (M.split Q F k).osm b s +
        (fun c => (M.code s).L (M.ftm Q F k (M.run F k) (M.split Q F k) (.out s b) c)) +
        (M.split Q F k).ofr b s + ((M.split Q F k).osm b s +
        (fun c => (M.code s).L (M.ftm Q F k (M.run F k) (M.split Q F k) (.out s b) c))) =
        (M.split Q F k).ofr b s by c2]
    exact hgauge
  · simp only [excAt, hop, Op.isOEv, if_true, Op.sec] at hXk
    have hdec := z2_eq_of_add hXk
    have hy := M.yo_split Q F k (.meas s b) rfl
    simp only [ye, hop, Code.lbit]
    simp only [Op.sec] at hdec hy
    rw [hdec, hy]
    simp only [osmE, ofrE]
    rw [show (M.split Q F k).osm b s +
        (fun c => (M.code s).L (M.ftm Q F k (M.run F k) (M.split Q F k) (.meas s b) c)) +
        (M.split Q F k).ofr b s + ((M.split Q F k).osm b s +
        (fun c => (M.code s).L (M.ftm Q F k (M.run F k) (M.split Q F k) (.meas s b) c))) =
        (M.split Q F k).ofr b s by c2]
    exact hgauge

/-- **The honest consequence for an output block.** In the situation of `out_logical_eq`, if
moreover every outer reading of the gauge cone of `(b, s)` has a stabilizer-type contract in its
sector and is not junk, the hierarchical decoding of the output has logical error `0`. -/
theorem out_logical (hQ : M.Valid Q) (F : Finset S) (k : ℕ) (s : Bool) (b : B)
    (hop : M.prog[k]? = some (.out s b) ∨ M.prog[k]? = some (.meas s b))
    (hX : ∀ k' < k, ∀ s' b', M.prog[k']? = some (.ec2 s' b') → F ∉ M.Exc Q k')
    (hXk : F ∉ M.Exc Q k)
    (hG : ∀ q ∈ gcones M.prog k b s, M.stb2 q = true ∧ F ∉ M.J2 q) :
    (M.code2 s).lbit (M.ye F k) = 0 := by
  rw [M.out_logical_eq Q F k s b hop hX hXk]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  have hs := gcones_sec k b s q hq
  have h := hQ.o_stb q F (hG q hq).2 (hG q hq).1
  rw [hs] at h
  exact (M.code2 s).L_stb h

/-- **With the closure theorem.** If `X : TwoLevelC` carries the outer events of the model
(every outer EC event before `k` and the event `k` are outer events of `X`), and the outer
readings of the gauge cone of the output are delivered stabilizer-type readings, then a fault
pattern outside `X.Final` decodes the output with logical error `0`; hence, under `X.Hyp`
(whose `E_D1`, `O_D1` are `E_D1`, `O_D1` above) and local-stochastic noise,
`Pr[the hierarchical decoding of the output has a logical error] ≤ U`. -/
theorem out_closure (hQ : M.Valid Q) {Q1 ι Ω : Type*} [DecidableEq Q1] [Fintype Ω]
    (X : Columns.TwoLevelC S I Cc ι Q1 (ℕ × Bool) Ω) (oev : Ω → ℕ)
    (hExc : ∀ o, X.Exc o = M.Exc Q (oev o)) (hJ2 : X.J2 = M.J2)
    (k : ℕ) (s : Bool) (b : B)
    (hop : M.prog[k]? = some (.out s b) ∨ M.prog[k]? = some (.meas s b))
    (hcov : ∀ k' < k, ∀ s' b', M.prog[k']? = some (.ec2 s' b') → ∃ o, oev o = k')
    (hk : ∃ o, oev o = k)
    (hG : ∀ q ∈ gcones M.prog k b s, M.stb2 q = true ∧ q ∈ X.del2) :
    (∀ F, F ∉ X.Final → (M.code2 s).lbit (M.ye F k) = 0) ∧
    ∀ (w : S → ℝ), X.Hyp w → ∀ {P : Finset S → ℝ}, (∀ F, 0 ≤ P F) → CoverAlgebra.LS P w →
      CoverAlgebra.Pr P (univ.filter (fun F => (M.code2 s).lbit (M.ye F k) ≠ 0)) ≤ X.U w := by
  have key : ∀ F, F ∉ X.Final → (M.code2 s).lbit (M.ye F k) = 0 := by
    intro F hF
    have hF' : ¬ ((∃ b ∈ X.del2, F ∈ X.J2 b) ∨ ∃ o, F ∈ X.Exc o) := by
      intro h; exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hF'
    obtain ⟨hJ, hE⟩ := hF'
    refine M.out_logical Q hQ F k s b hop (fun k' hk' s' b' h => ?_) ?_ (fun q hq => ?_)
    · obtain ⟨o, rfl⟩ := hcov k' hk' s' b' h
      rw [← hExc]; exact hE o
    · obtain ⟨o, rfl⟩ := hk
      rw [← hExc]; exact hE o
    · refine ⟨(hG q hq).1, ?_⟩
      rw [← hJ2]; exact hJ q (hG q hq).2
  refine ⟨key, fun w hXw P hP hLS => le_trans ?_ (Columns.TwoLevelC.closure_pr hP hLS hXw)⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro F hF
    by_contra hn
    exact (Finset.mem_filter.mp hF).2 (key F hn)
  · intro F _ _; exact hP F

end Model

end ConeSem

#print axioms ConeSem.Model.invB
#print axioms ConeSem.Model.invO
#print axioms ConeSem.Model.T3
#print axioms ConeSem.Model.O_D1
#print axioms ConeSem.Model.gauge
#print axioms ConeSem.Model.out_logical_eq
#print axioms ConeSem.Model.out_logical
#print axioms ConeSem.Model.out_closure

end FTQC
