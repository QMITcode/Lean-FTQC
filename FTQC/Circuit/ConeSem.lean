/-
Stage 9, part 2: the binary pattern model of transversal CSS programs with Steane-style error
correction, the static (Flow) cones, the bookkeeping split, the inner cone theorem T1 and the
evolution of the logical values of the frames T2.

Everything is a function of the fault set `F : Finset S`; the adversary `adv F ℓ side s` gives
the bit a faulty location `ℓ ∈ F` inserts on the `side`-th block it touches in sector `s`
(it may depend on all of `F`); a location not in `F` inserts nothing. All theorems hold for
every adversary and every input function (they are fields of `Model`).

Sectors: `false` = X, `true` = Z. A block of the program is a family of inner blocks indexed by
the columns `Cc` (a single-level program takes `Cc = Unit`); every op acts column-wise. A
location class is `(k, r)`: op index `k`, role `r` (`false` = gate/idle, `true` =
measurement); its physical location at column `c`, coordinate `i` is `loc (k, r) c i`.

Ops (see `Op`): `new b` (inner reading `rd k c` at every column), `new2 b` (outer reading `k`),
`cx c t`, `idle b`, `ec s b` (inner Steane EC half for sector `s` with reading `rd k c`;
`ec false` = ECa, `ec true` = ECb), `ec2 s b` (outer EC half; `ec2 false` = EC2a + the X half
of EC2b, `ec2 true` = the Z half of EC2b), `meas s b` (destructive decoded measurement seeing
sector `s`: MZ sees X = `meas false`), `out s b` (noiseless decoding of an output block).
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

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Finset Pattern

namespace ConeSem

/-! ## 1. Programs and static cones -/

/-- The operations of a program (one list, time ordered; idles explicit). -/
inductive Op (B : Type) where
  | new (b : B)
  | new2 (b : B)
  | cx (c t : B)
  | idle (b : B)
  | ec (s : Bool) (b : B)
  | ec2 (s : Bool) (b : B)
  | meas (s : Bool) (b : B)
  | out (s : Bool) (b : B)
  deriving DecidableEq, Repr

namespace Op
variable {B : Type}
/-- the sector of a decoding op -/
def sec : Op B → Bool
  | ec s _ => s | ec2 s _ => s | meas s _ => s | out s _ => s | _ => false
/-- ops carrying an inner decoding event (one per column) -/
def isEv : Op B → Bool
  | ec _ _ => true | ec2 _ _ => true | meas _ _ => true | out _ _ => true | _ => false
/-- ops carrying an outer decoding event -/
def isOEv : Op B → Bool
  | ec2 _ _ => true | meas _ _ => true | out _ _ => true | _ => false
end Op

/-- A symbolic inner cone: location classes, inner reading slots `(k, s)` (the reading
`rd k c` in sector `s` at column `c`) and outer-reading inner cones `(k, s)` (the given
per-column cone `K2loc (k, s) c`, `K2anc (k, s) c` of outer reading `k`). -/
structure ICone where
  cls : List (ℕ × Bool)
  slots : List (ℕ × Bool)
  k2 : List (ℕ × Bool)
  deriving DecidableEq, Repr

def ICone.nil : ICone := ⟨[], [], []⟩
def ICone.app (K K' : ICone) : ICone := ⟨K.cls ++ K'.cls, K.slots ++ K'.slots, K.k2 ++ K'.k2⟩
def ICone.gate (k : ℕ) : ICone := ⟨[(k, false)], [], []⟩

/-- A symbolic outer cone: inner decoding events (op indices; at column `c` the event is
`(k, c)`) and outer readings `(k, s)`. -/
structure OCone where
  evs : List ℕ
  rds : List (ℕ × Bool)
  deriving DecidableEq, Repr

def OCone.nil : OCone := ⟨[], []⟩
def OCone.app (K K' : OCone) : OCone := ⟨K.evs ++ K'.evs, K.rds ++ K'.rds⟩

section Static

variable {B : Type} [DecidableEq B]

/-- Flow's inner rules (`cones.py`, `_new`, `_gate`, `_ec_a`, `_ec_b`, `_ec2_a`, `_ec2_b`,
`_layer` idles): the inner cone of every block and sector after op `k`. -/
def cstep (k : ℕ) (C : B → Bool → ICone) (op : Op B) (b' : B) (s : Bool) : ICone :=
  match op with
  | .new b => if b' = b then ⟨[], [(k, s)], []⟩ else C b' s
  | .new2 b => if b' = b then ⟨[], [], [(k, s)]⟩ else C b' s
  | .cx c t => (((C b' s).app (if b' = t ∧ s = false then C c false else .nil)).app
      (if b' = c ∧ s = true then C t true else .nil)).app
      (if b' = c ∨ b' = t then ICone.gate k else .nil)
  | .idle b => (C b' s).app (if b' = b then ICone.gate k else .nil)
  | .ec s0 b => if b' = b then
      (if s = s0 then ⟨[(k, false), (k, true)], [(k, s)], []⟩
       else (C b s).app ⟨[(k, false)], [(k, s)], []⟩) else C b' s
  | .ec2 s0 b => if b' = b then
      (if s = s0 then (C b s).app (ICone.gate k)
       else (C b s).app ⟨[(k, false)], [], [(k, s)]⟩) else C b' s
  | .meas _ _ => C b' s
  | .out _ _ => C b' s

/-- inner cones after the first `n` ops -/
def cones (prog : List (Op B)) : ℕ → B → Bool → ICone
  | 0 => fun _ _ => .nil
  | n + 1 => match prog[n]? with
    | some op => cstep n (cones prog n) op
    | none => cones prog n

/-- the inner cone of the decoding event of op `k`, from the cones `C` before it -/
def econe (k : ℕ) (C : B → Bool → ICone) (op : Op B) : ICone :=
  match op with
  | .ec s b => (C b s).app ⟨[(k, false), (k, true)], [(k, s)], []⟩
  | .ec2 s b => (C b s).app ⟨[(k, false), (k, true)], [], [(k, s)]⟩
  | .meas s b => (C b s).app ⟨[(k, true)], [], []⟩
  | .out s b => C b s
  | _ => .nil

/-- **The inner cone of event `k`** (a computable function of the program) -/
def ecOf (prog : List (Op B)) (k : ℕ) : ICone :=
  match prog[k]? with
  | some op => econe k (cones prog k) op
  | none => .nil

/-- the sector of op `k` -/
def secAt (prog : List (Op B)) (k : ℕ) : Bool :=
  match prog[k]? with
  | some op => op.sec
  | none => false

/-- Flow's outer rules: the outer cone of every block and sector after op `k`. -/
def ostep (k : ℕ) (O : B → Bool → OCone) (op : Op B) (b' : B) (s : Bool) : OCone :=
  match op with
  | .new b => if b' = b then .nil else O b' s
  | .new2 b => if b' = b then ⟨[], [(k, s)]⟩ else O b' s
  | .cx c t => ((O b' s).app (if b' = t ∧ s = false then O c false else .nil)).app
      (if b' = c ∧ s = true then O t true else .nil)
  | .idle _ => O b' s
  | .ec s0 b => if b' = b then (if s = s0 then (O b s).app ⟨[k], []⟩ else O b s) else O b' s
  | .ec2 s0 b => if b' = b then
      (if s = s0 then ⟨[k], [(k, s)]⟩ else (O b s).app ⟨[], [(k, s)]⟩) else O b' s
  | .meas _ _ => O b' s
  | .out _ _ => O b' s

def ocones (prog : List (Op B)) : ℕ → B → Bool → OCone
  | 0 => fun _ _ => .nil
  | n + 1 => match prog[n]? with
    | some op => ostep n (ocones prog n) op
    | none => ocones prog n

def oecone (k : ℕ) (O : B → Bool → OCone) (op : Op B) : OCone :=
  match op with
  | .ec2 s b => (O b s).app ⟨[k], [(k, s)]⟩
  | .meas s b => (O b s).app ⟨[k], []⟩
  | .out s b => (O b s).app ⟨[k], []⟩
  | _ => .nil

/-- **The outer cone of outer event `k`** -/
def oecOf (prog : List (Op B)) (k : ℕ) : OCone :=
  match prog[k]? with
  | some op => oecone k (ocones prog k) op
  | none => .nil

/-- the outer readings whose frame's logical value reaches a block (gauge cone) -/
def gstep (k : ℕ) (G : B → Bool → List (ℕ × Bool)) (op : Op B) (b' : B) (s : Bool) :
    List (ℕ × Bool) :=
  match op with
  | .new b => if b' = b then [] else G b' s
  | .new2 b => if b' = b then [(k, s)] else G b' s
  | .cx c t => G b' s ++ (if b' = t ∧ s = false then G c false else [])
      ++ (if b' = c ∧ s = true then G t true else [])
  | .ec2 s0 b => if b' = b then (if s = s0 then G b s else G b s ++ [(k, s)]) else G b' s
  | _ => G b' s

def gcones (prog : List (Op B)) : ℕ → B → Bool → List (ℕ × Bool)
  | 0 => fun _ _ => []
  | n + 1 => match prog[n]? with
    | some op => gstep n (gcones prog n) op
    | none => gcones prog n

lemma cones_some {prog : List (Op B)} {n : ℕ} {op : Op B} (h : prog[n]? = some op) :
    cones prog (n + 1) = cstep n (cones prog n) op := by simp [cones, h]
lemma cones_none {prog : List (Op B)} {n : ℕ} (h : prog[n]? = none) :
    cones prog (n + 1) = cones prog n := by simp [cones, h]
lemma ocones_some {prog : List (Op B)} {n : ℕ} {op : Op B} (h : prog[n]? = some op) :
    ocones prog (n + 1) = ostep n (ocones prog n) op := by simp [ocones, h]
lemma ocones_none {prog : List (Op B)} {n : ℕ} (h : prog[n]? = none) :
    ocones prog (n + 1) = ocones prog n := by simp [ocones, h]
lemma gcones_some {prog : List (Op B)} {n : ℕ} {op : Op B} (h : prog[n]? = some op) :
    gcones prog (n + 1) = gstep n (gcones prog n) op := by simp [gcones, h]
lemma gcones_none {prog : List (Op B)} {n : ℕ} (h : prog[n]? = none) :
    gcones prog (n + 1) = gcones prog n := by simp [gcones, h]
lemma ecOf_some {prog : List (Op B)} {k : ℕ} {op : Op B} (h : prog[k]? = some op) :
    ecOf prog k = econe k (cones prog k) op := by simp [ecOf, h]
lemma oecOf_some {prog : List (Op B)} {k : ℕ} {op : Op B} (h : prog[k]? = some op) :
    oecOf prog k = oecone k (ocones prog k) op := by simp [oecOf, h]

end Static

/-! ## 2. The model -/

/-- A program on a CSS code with its physical data. `code s` is the inner code of sector `s`,
`code2 s` the outer code. `rd k c` is the inner reading (physical inner ancilla) consumed by op
`k` (`new`, `ec`) at column `c`; an inner reading in sector `s` is `(r, s)`. An outer reading
is `(k, s)`: op `k` (`new2`, `ec2`) in sector `s`. Contract data: `J1`, `D1`, `stb1` (inner
readings), `K2loc`, `K2anc` (per-column inner cones of outer readings), `J2`, `D2`, `stb2`
(outer readings). Run data: `adv`, `inp1` (honest pattern of an inner reading), `inp2`
(honest per-column pattern of an outer reading). -/
structure Model (S I Cc R1 : Type*) (B : Type) [Fintype I] [Fintype Cc] where
  code : Bool → Code I
  code2 : Bool → Code Cc
  prog : List (Op B)
  loc : ℕ × Bool → Cc → I → S
  rd : ℕ → Cc → R1
  K2loc : ℕ × Bool → Cc → I → Finset S
  K2anc : ℕ × Bool → Cc → List (R1 × Bool)
  J1 : R1 × Bool → Finset (Finset S)
  D1 : R1 × Bool → I → Finset (Finset S)
  stb1 : R1 × Bool → Bool
  J2 : ℕ × Bool → Finset (Finset S)
  D2 : ℕ × Bool → Cc → Finset (Finset S)
  stb2 : ℕ × Bool → Bool
  adv : Finset S → S → Bool → Bool → ZMod 2
  inp1 : R1 × Bool → Finset S → I → ZMod 2
  inp2 : ℕ × Bool → Cc → Finset S → I → ZMod 2

/-- The bookkeeping split of the readings: `d1` (small part of an inner reading; its frame is
`inp1 + d1`), `d2` (small part of an outer reading at a column; frame `inp2 + d2`) and `oy`
(the outer small part of the vector of logical values of the frames of an outer reading). -/
structure Split (S I Cc R1 : Type*) where
  d1 : R1 × Bool → Finset S → I → ZMod 2
  d2 : ℕ × Bool → Cc → Finset S → I → ZMod 2
  oy : ℕ × Bool → Finset S → Cc → ZMod 2

/-- honest state: the pattern of every block, sector, column -/
abbrev St (B : Type) (I Cc : Type*) := B → Bool → Cc → I → ZMod 2

/-- split state: inner small part, inner frame, outer small part, outer frame -/
structure SSt (B : Type) (I Cc : Type*) where
  sm : St B I Cc
  fr : St B I Cc
  osm : B → Bool → Cc → ZMod 2
  ofr : B → Bool → Cc → ZMod 2

namespace Model

variable {S I Cc R1 : Type*} {B : Type} [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype Cc] [DecidableEq Cc] [DecidableEq R1] [DecidableEq B]

variable (M : Model S I Cc R1 B)

/-! ### Honest semantics -/

/-- the faults of location class `κ` on the `side`-th touched block, sector `s`, column `c` -/
def flt (F : Finset S) (κ : ℕ × Bool) (side s : Bool) (c : Cc) : I → ZMod 2 :=
  fun i => if M.loc κ c i ∈ F then M.adv F (M.loc κ c i) side s else 0

/-- the pattern seen by the decoder of the event of op `k` at column `c`, state `x` -/
def seen (F : Finset S) (k : ℕ) (x : St B I Cc) (op : Op B) (c : Cc) : I → ZMod 2 :=
  match op with
  | .ec s b => M.inp1 (M.rd k c, s) F + x b s c + M.flt F (k, false) true s c
      + M.flt F (k, true) true s c
  | .ec2 s b => M.inp2 (k, s) c F + x b s c + M.flt F (k, false) true s c
      + M.flt F (k, true) true s c
  | .meas s b => x b s c + M.flt F (k, true) false s c
  | .out s b => x b s c
  | _ => 0

/-- the seen outer pattern: inner decoding per column, then the logical value -/
def yo (F : Finset S) (k : ℕ) (x : St B I Cc) (op : Op B) : Cc → ZMod 2 :=
  fun c => (M.code op.sec).lbit (M.seen F k x op c)

/-- one op of the honest machine -/
def step (F : Finset S) (k : ℕ) (x : St B I Cc) (op : Op B) : St B I Cc :=
  match op with
  | .new b => fun b' s c => if b' = b then M.inp1 (M.rd k c, s) F else x b' s c
  | .new2 b => fun b' s c => if b' = b then M.inp2 (k, s) c F else x b' s c
  | .cx c0 t => fun b' s c => x b' s c + (if b' = t ∧ s = false then x c0 false c else 0)
      + (if b' = c0 ∧ s = true then x t true c else 0)
      + (if b' = c0 then M.flt F (k, false) false s c else 0)
      + (if b' = t then M.flt F (k, false) true s c else 0)
  | .idle b => fun b' s c => x b' s c + (if b' = b then M.flt F (k, false) false s c else 0)
  | .ec s0 b => fun b' s c => if b' = b then
      (if s = s0 then x b s c + M.flt F (k, false) false s c
          + (M.code s).dec (M.seen F k x (.ec s0 b) c)
       else x b s c + M.inp1 (M.rd k c, s) F + M.flt F (k, false) false s c)
      else x b' s c
  | .ec2 s0 b => fun b' s c => if b' = b then
      (if s = s0 then x b s c + M.flt F (k, false) false s c
          + bmul ((M.code2 s).dec (M.yo F k x (.ec2 s0 b)) c) (M.code s).lrep
       else x b s c + M.inp2 (k, s) c F + M.flt F (k, false) false s c)
      else x b' s c
  | .meas _ _ => x
  | .out _ _ => x

/-- **The honest machine**: the state after the first `n` ops -/
def run (F : Finset S) : ℕ → St B I Cc
  | 0 => fun _ _ _ => 0
  | n + 1 => match M.prog[n]? with
    | some op => M.step F n (run F n) op
    | none => run F n

lemma run_some {F : Finset S} {n : ℕ} {op : Op B} (h : M.prog[n]? = some op) :
    M.run F (n + 1) = M.step F n (M.run F n) op := by simp [run, h]
lemma run_none {F : Finset S} {n : ℕ} (h : M.prog[n]? = none) :
    M.run F (n + 1) = M.run F n := by simp [run, h]

/-- the honest seen inner pattern of event `(k, c)` -/
def xe (F : Finset S) (k : ℕ) (c : Cc) : I → ZMod 2 :=
  match M.prog[k]? with
  | some op => M.seen F k (M.run F k) op c
  | none => 0

/-- the honest seen outer pattern of outer event `k` (inner decoding of every column, then
the inner logical value); its hierarchical logical error is `(M.code2 s).lbit (M.ye F k)` -/
def ye (F : Finset S) (k : ℕ) : Cc → ZMod 2 :=
  match M.prog[k]? with
  | some op => M.yo F k (M.run F k) op
  | none => 0

/-! ### Cones at a column -/

/-- locations of coordinate `i` of the cone `K` at column `c` -/
def Lc (K : ICone) (c : Cc) (i : I) : Finset S :=
  (K.cls.map (fun κ => M.loc κ c i)).toFinset ∪ K.k2.toFinset.biUnion (fun q => M.K2loc q c i)

/-- inner readings of the cone `K` at column `c` -/
def Ac (K : ICone) (c : Cc) : List (R1 × Bool) :=
  K.slots.map (fun q => (M.rd q.1 c, q.2)) ++ K.k2.flatMap (fun q => M.K2anc q c)

/-- coordinate `i` is dirty in the cone `K` at column `c` (the predicate of `dirtSet`) -/
def Dty (F : Finset S) (K : ICone) (c : Cc) (i : I) : Prop :=
  (∃ ℓ ∈ M.Lc K c i, ℓ ∈ F) ∨ ∃ a ∈ M.Ac K c, F ∈ M.D1 a i

/-- no reading of the cone is junk -/
def NJ (F : Finset S) (K : ICone) (c : Cc) : Prop := ∀ a ∈ M.Ac K c, F ∉ M.J1 a

variable {M}

lemma mem_Lc {K : ICone} {c : Cc} {i : I} {ℓ : S} :
    ℓ ∈ M.Lc K c i ↔ (∃ κ ∈ K.cls, M.loc κ c i = ℓ) ∨ ∃ q ∈ K.k2, ℓ ∈ M.K2loc q c i := by
  simp [Lc]

lemma mem_Ac {K : ICone} {c : Cc} {a : R1 × Bool} :
    a ∈ M.Ac K c ↔ (∃ q ∈ K.slots, (M.rd q.1 c, q.2) = a) ∨ ∃ q ∈ K.k2, a ∈ M.K2anc q c := by
  simp [Ac]

lemma Lc_app_l {K K' : ICone} {c : Cc} {i : I} {ℓ : S} (h : ℓ ∈ M.Lc K c i) :
    ℓ ∈ M.Lc (K.app K') c i := by
  rw [mem_Lc] at h ⊢
  rcases h with ⟨κ, hκ, h⟩ | ⟨q, hq, h⟩
  · exact Or.inl ⟨κ, List.mem_append_left _ hκ, h⟩
  · exact Or.inr ⟨q, List.mem_append_left _ hq, h⟩

lemma Lc_app_r {K K' : ICone} {c : Cc} {i : I} {ℓ : S} (h : ℓ ∈ M.Lc K' c i) :
    ℓ ∈ M.Lc (K.app K') c i := by
  rw [mem_Lc] at h ⊢
  rcases h with ⟨κ, hκ, h⟩ | ⟨q, hq, h⟩
  · exact Or.inl ⟨κ, List.mem_append_right _ hκ, h⟩
  · exact Or.inr ⟨q, List.mem_append_right _ hq, h⟩


lemma mem_Ac_app {K K' : ICone} {c : Cc} {a : R1 × Bool} :
    a ∈ M.Ac (K.app K') c ↔ a ∈ M.Ac K c ∨ a ∈ M.Ac K' c := by
  simp only [mem_Ac, ICone.app, List.mem_append]
  constructor
  · rintro (⟨q, hq | hq, h⟩ | ⟨q, hq | hq, h⟩)
    · exact Or.inl (Or.inl ⟨q, hq, h⟩)
    · exact Or.inr (Or.inl ⟨q, hq, h⟩)
    · exact Or.inl (Or.inr ⟨q, hq, h⟩)
    · exact Or.inr (Or.inr ⟨q, hq, h⟩)
  · rintro ((⟨q, hq, h⟩ | ⟨q, hq, h⟩) | (⟨q, hq, h⟩ | ⟨q, hq, h⟩))
    · exact Or.inl ⟨q, Or.inl hq, h⟩
    · exact Or.inr ⟨q, Or.inl hq, h⟩
    · exact Or.inl ⟨q, Or.inr hq, h⟩
    · exact Or.inr ⟨q, Or.inr hq, h⟩

lemma Dty_app_l {F : Finset S} {K K' : ICone} {c : Cc} {i : I} (h : M.Dty F K c i) :
    M.Dty F (K.app K') c i := by
  rcases h with ⟨ℓ, hℓ, h⟩ | ⟨a, ha, h⟩
  · exact Or.inl ⟨ℓ, Lc_app_l hℓ, h⟩
  · exact Or.inr ⟨a, mem_Ac_app.mpr (Or.inl ha), h⟩

lemma Dty_app_r {F : Finset S} {K K' : ICone} {c : Cc} {i : I} (h : M.Dty F K' c i) :
    M.Dty F (K.app K') c i := by
  rcases h with ⟨ℓ, hℓ, h⟩ | ⟨a, ha, h⟩
  · exact Or.inl ⟨ℓ, Lc_app_r hℓ, h⟩
  · exact Or.inr ⟨a, mem_Ac_app.mpr (Or.inr ha), h⟩

lemma NJ_app {F : Finset S} {K K' : ICone} {c : Cc} :
    M.NJ F (K.app K') c ↔ M.NJ F K c ∧ M.NJ F K' c := by
  unfold NJ
  constructor
  · intro h
    exact ⟨fun a ha => h a (mem_Ac_app.mpr (Or.inl ha)),
      fun a ha => h a (mem_Ac_app.mpr (Or.inr ha))⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases mem_Ac_app.mp ha with ha | ha
    exacts [h1 a ha, h2 a ha]

lemma Dty_ite {p : Prop} [Decidable p] {F : Finset S} {K : ICone} {c : Cc} {i : I} (hp : p)
    (h : M.Dty F K c i) : M.Dty F (if p then K else .nil) c i := by
  rw [if_pos hp]; exact h

lemma NJ_ite {p : Prop} [Decidable p] {F : Finset S} {K : ICone} {c : Cc} (hp : p)
    (h : M.NJ F (if p then K else .nil) c) : M.NJ F K c := by
  rw [if_pos hp] at h; exact h

lemma Dty_cls {F : Finset S} {K : ICone} {c : Cc} {i : I} {κ : ℕ × Bool} (hκ : κ ∈ K.cls)
    (h : M.loc κ c i ∈ F) : M.Dty F K c i :=
  Or.inl ⟨_, mem_Lc.mpr (Or.inl ⟨κ, hκ, rfl⟩), h⟩

lemma Ac_slot {K : ICone} {c : Cc} {q : ℕ × Bool} (hq : q ∈ K.slots) :
    (M.rd q.1 c, q.2) ∈ M.Ac K c :=
  mem_Ac.mpr (Or.inl ⟨q, hq, rfl⟩)

lemma Dty_k2 {F : Finset S} {K : ICone} {c : Cc} {i : I} {q : ℕ × Bool} (hq : q ∈ K.k2)
    (h : (∃ ℓ ∈ M.K2loc q c i, ℓ ∈ F) ∨ ∃ a ∈ M.K2anc q c, F ∈ M.D1 a i) : M.Dty F K c i := by
  rcases h with ⟨ℓ, hℓ, h⟩ | ⟨a, ha, h⟩
  · exact Or.inl ⟨ℓ, mem_Lc.mpr (Or.inr ⟨q, hq, hℓ⟩), h⟩
  · exact Or.inr ⟨a, mem_Ac.mpr (Or.inr ⟨q, hq, ha⟩), h⟩

lemma NJ_k2 {F : Finset S} {K : ICone} {c : Cc} {q : ℕ × Bool} (hq : q ∈ K.k2)
    (h : M.NJ F K c) : ∀ a ∈ M.K2anc q c, F ∉ M.J1 a :=
  fun a ha => h a (mem_Ac.mpr (Or.inr ⟨q, hq, ha⟩))

lemma flt_ne {F : Finset S} {κ : ℕ × Bool} {side s : Bool} {c : Cc} {i : I}
    (h : M.flt F κ side s c i ≠ 0) : M.loc κ c i ∈ F := by
  simp only [flt] at h
  by_contra hc
  simp [hc] at h

end Model

lemma ite_ne {α : Type*} {p : Prop} [Decidable p] {v : α → ZMod 2} {i : α}
    (h : (if p then v else 0) i ≠ 0) : p ∧ v i ≠ 0 := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; exact (h rfl).elim

lemma ite_mem {α : Type*} {N : AddSubgroup (α → ZMod 2)} {p : Prop} [Decidable p]
    {v : α → ZMod 2} (h : p → v ∈ N) : (if p then v else 0) ∈ N := by
  by_cases hp : p
  · rw [if_pos hp]; exact h hp
  · rw [if_neg hp]; exact N.zero_mem

namespace Model

variable {S I Cc R1 : Type*} {B : Type} [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype Cc] [DecidableEq Cc] [DecidableEq R1] [DecidableEq B]

variable (M : Model S I Cc R1 B) (Q : Split S I Cc R1)

/-! ### The bookkeeping split -/

/-- frame of an inner reading -/
def aC (F : Finset S) (r : R1 × Bool) : I → ZMod 2 := M.inp1 r F + Q.d1 r F
/-- frame of an outer reading at a column -/
def oC (F : Finset S) (q : ℕ × Bool) (c : Cc) : I → ZMod 2 := M.inp2 q c F + Q.d2 q c F
/-- the vector of logical values of the frames of an outer reading -/
def Yv (F : Finset S) (q : ℕ × Bool) : Cc → ZMod 2 := fun c => (M.code q.2).L (M.oC Q F q c)
/-- the outer frame of an outer reading -/
def yC (F : Finset S) (q : ℕ × Bool) : Cc → ZMod 2 := M.Yv Q F q + Q.oy q F

/-- small part of the seen pattern of the event of op `k` -/
def smE (F : Finset S) (k : ℕ) (σ : SSt B I Cc) (op : Op B) (c : Cc) : I → ZMod 2 :=
  match op with
  | .ec s b => Q.d1 (M.rd k c, s) F + σ.sm b s c + M.flt F (k, false) true s c
      + M.flt F (k, true) true s c
  | .ec2 s b => Q.d2 (k, s) c F + σ.sm b s c + M.flt F (k, false) true s c
      + M.flt F (k, true) true s c
  | .meas s b => σ.sm b s c + M.flt F (k, true) false s c
  | .out s b => σ.sm b s c
  | _ => 0

/-- frame part of the seen pattern of the event of op `k` -/
def frE (F : Finset S) (k : ℕ) (σ : SSt B I Cc) (op : Op B) (c : Cc) : I → ZMod 2 :=
  match op with
  | .ec s b => M.aC Q F (M.rd k c, s) + σ.fr b s c
  | .ec2 s b => M.oC Q F (k, s) c + σ.fr b s c
  | .meas s b => σ.fr b s c
  | .out s b => σ.fr b s c
  | _ => 0

/-- the failure term `dec(x_e) + small_e` of an inner event (zero iff the decoder returns the
small part) -/
def ftm (F : Finset S) (k : ℕ) (x : St B I Cc) (σ : SSt B I Cc) (op : Op B) (c : Cc) :
    I → ZMod 2 :=
  (M.code op.sec).dec (M.seen F k x op c) + M.smE Q F k σ op c

/-- outer small part of the seen outer pattern -/
def osmE (F : Finset S) (k : ℕ) (x : St B I Cc) (σ : SSt B I Cc) (op : Op B) : Cc → ZMod 2 :=
  match op with
  | .ec2 s b => Q.oy (k, s) F + σ.osm b s + (fun c => (M.code s).L (M.ftm Q F k x σ (.ec2 s b) c))
  | .meas s b => σ.osm b s + (fun c => (M.code s).L (M.ftm Q F k x σ (.meas s b) c))
  | .out s b => σ.osm b s + (fun c => (M.code s).L (M.ftm Q F k x σ (.out s b) c))
  | _ => 0

/-- outer frame part of the seen outer pattern -/
def ofrE (F : Finset S) (k : ℕ) (σ : SSt B I Cc) (op : Op B) : Cc → ZMod 2 :=
  match op with
  | .ec2 s b => M.yC Q F (k, s) + σ.ofr b s
  | .meas s b => σ.ofr b s
  | .out s b => σ.ofr b s
  | _ => 0

/-- one op of the split machine (it reads the honest state `x` only through the decoders) -/
def sstep (F : Finset S) (k : ℕ) (x : St B I Cc) (σ : SSt B I Cc) (op : Op B) : SSt B I Cc :=
  match op with
  | .new b =>
    { sm := fun b' s c => if b' = b then Q.d1 (M.rd k c, s) F else σ.sm b' s c
      fr := fun b' s c => if b' = b then M.aC Q F (M.rd k c, s) else σ.fr b' s c
      osm := fun b' s => if b' = b then (fun c => (M.code s).L (M.aC Q F (M.rd k c, s)))
        else σ.osm b' s
      ofr := fun b' s => if b' = b then 0 else σ.ofr b' s }
  | .new2 b =>
    { sm := fun b' s c => if b' = b then Q.d2 (k, s) c F else σ.sm b' s c
      fr := fun b' s c => if b' = b then M.oC Q F (k, s) c else σ.fr b' s c
      osm := fun b' s => if b' = b then Q.oy (k, s) F else σ.osm b' s
      ofr := fun b' s => if b' = b then M.yC Q F (k, s) else σ.ofr b' s }
  | .cx c0 t =>
    { sm := fun b' s c => σ.sm b' s c + (if b' = t ∧ s = false then σ.sm c0 false c else 0)
        + (if b' = c0 ∧ s = true then σ.sm t true c else 0)
        + (if b' = c0 then M.flt F (k, false) false s c else 0)
        + (if b' = t then M.flt F (k, false) true s c else 0)
      fr := fun b' s c => σ.fr b' s c + (if b' = t ∧ s = false then σ.fr c0 false c else 0)
        + (if b' = c0 ∧ s = true then σ.fr t true c else 0)
      osm := fun b' s => σ.osm b' s + (if b' = t ∧ s = false then σ.osm c0 false else 0)
        + (if b' = c0 ∧ s = true then σ.osm t true else 0)
      ofr := fun b' s => σ.ofr b' s + (if b' = t ∧ s = false then σ.ofr c0 false else 0)
        + (if b' = c0 ∧ s = true then σ.ofr t true else 0) }
  | .idle b =>
    { sm := fun b' s c => σ.sm b' s c + (if b' = b then M.flt F (k, false) false s c else 0)
      fr := σ.fr
      osm := σ.osm
      ofr := σ.ofr }
  | .ec s0 b =>
    { sm := fun b' s c => if b' = b then
          (if s = s0 then Q.d1 (M.rd k c, s) F + M.flt F (k, false) true s c
              + M.flt F (k, true) true s c + M.flt F (k, false) false s c
           else σ.sm b s c + Q.d1 (M.rd k c, s) F + M.flt F (k, false) false s c)
        else σ.sm b' s c
      fr := fun b' s c => if b' = b then
          (if s = s0 then M.seen F k x (.ec s0 b) c + (M.code s).dec (M.seen F k x (.ec s0 b) c)
              + M.aC Q F (M.rd k c, s)
           else σ.fr b s c + M.aC Q F (M.rd k c, s))
        else σ.fr b' s c
      osm := fun b' s => if b' = b then
          (if s = s0 then σ.osm b s + (fun c => (M.code s).L (M.ftm Q F k x σ (.ec s0 b) c))
           else σ.osm b s + (fun c => (M.code s).L (M.aC Q F (M.rd k c, s))))
        else σ.osm b' s
      ofr := σ.ofr }
  | .ec2 s0 b =>
    { sm := fun b' s c => if b' = b then
          (if s = s0 then σ.sm b s c + M.flt F (k, false) false s c
           else σ.sm b s c + Q.d2 (k, s) c F + M.flt F (k, false) false s c)
        else σ.sm b' s c
      fr := fun b' s c => if b' = b then
          (if s = s0 then σ.fr b s c
              + bmul ((M.code2 s).dec (M.yo F k x (.ec2 s0 b)) c) (M.code s).lrep
           else σ.fr b s c + M.oC Q F (k, s) c)
        else σ.fr b' s c
      osm := fun b' s => if b' = b then
          (if s = s0 then Q.oy (k, s) F + (fun c => (M.code s).L (M.ftm Q F k x σ (.ec2 s0 b) c))
           else σ.osm b s + Q.oy (k, s) F)
        else σ.osm b' s
      ofr := fun b' s => if b' = b then
          (if s = s0 then M.yo F k x (.ec2 s0 b) + (M.code2 s).dec (M.yo F k x (.ec2 s0 b))
              + M.yC Q F (k, s)
           else σ.ofr b s + M.yC Q F (k, s))
        else σ.ofr b' s }
  | .meas _ _ => σ
  | .out _ _ => σ

/-- **The split machine** after the first `n` ops -/
def split (F : Finset S) : ℕ → SSt B I Cc
  | 0 => ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  | n + 1 => match M.prog[n]? with
    | some op => M.sstep Q F n (M.run F n) (split F n) op
    | none => split F n

lemma split_some {F : Finset S} {n : ℕ} {op : Op B} (h : M.prog[n]? = some op) :
    M.split Q F (n + 1) = M.sstep Q F n (M.run F n) (M.split Q F n) op := by simp [split, h]
lemma split_none {F : Finset S} {n : ℕ} (h : M.prog[n]? = none) :
    M.split Q F (n + 1) = M.split Q F n := by simp [split, h]

/-- The contracts of the readings, for a given split. -/
structure Valid : Prop where
  c1_nrm : ∀ r F, F ∉ M.J1 r → M.aC Q F r ∈ (M.code r.2).Nrm
  c1_stb : ∀ r F, F ∉ M.J1 r → M.stb1 r = true → M.aC Q F r ∈ (M.code r.2).Stb
  c1_dirt : ∀ r F i, F ∉ M.J1 r → Q.d1 r F i ≠ 0 → F ∈ M.D1 r i
  c2_nrm : ∀ q c F, (∀ a ∈ M.K2anc q c, F ∉ M.J1 a) → M.oC Q F q c ∈ (M.code q.2).Nrm
  c2_dirt : ∀ q c F i, (∀ a ∈ M.K2anc q c, F ∉ M.J1 a) → Q.d2 q c F i ≠ 0 →
    (∃ ℓ ∈ M.K2loc q c i, ℓ ∈ F) ∨ ∃ a ∈ M.K2anc q c, F ∈ M.D1 a i
  o_nrm : ∀ q F, F ∉ M.J2 q → M.yC Q F q ∈ (M.code2 q.2).Nrm
  o_stb : ∀ q F, F ∉ M.J2 q → M.stb2 q = true → M.yC Q F q ∈ (M.code2 q.2).Stb
  o_dirt : ∀ q F c, F ∉ M.J2 q → Q.oy q F c ≠ 0 → F ∈ M.D2 q c

/-! ### Events -/

/-- the failure term of the inner event `(k, c)` -/
def ftmAt (F : Finset S) (k : ℕ) (c : Cc) : I → ZMod 2 :=
  match M.prog[k]? with
  | some op => if op.isEv then M.ftm Q F k (M.run F k) (M.split Q F k) op c else 0
  | none => 0

/-- the outer failure term `dec2(y_o) + small_o` of the outer event `k` -/
def excAt (F : Finset S) (k : ℕ) : Cc → ZMod 2 :=
  match M.prog[k]? with
  | some op => if op.isOEv then (M.code2 op.sec).dec (M.yo F k (M.run F k) op)
      + M.osmE Q F k (M.run F k) (M.split Q F k) op else 0
  | none => 0

variable [Fintype S]

open Classical in
/-- **Fail**: the decoder of inner event `(k, c)` does not return the small part of what it
sees -/
def Fail (k : ℕ) (c : Cc) : Finset (Finset S) := univ.filter (fun F => M.ftmAt Q F k c ≠ 0)

open Classical in
/-- **Exc**: the outer decoder of outer event `k` does not return the outer small part -/
def Exc (k : ℕ) : Finset (Finset S) := univ.filter (fun F => M.excAt Q F k ≠ 0)

lemma mem_Fail {k : ℕ} {c : Cc} {F : Finset S} : F ∈ M.Fail Q k c ↔ M.ftmAt Q F k c ≠ 0 := by
  unfold Fail; simp

lemma mem_Exc {k : ℕ} {F : Finset S} : F ∈ M.Exc Q k ↔ M.excAt Q F k ≠ 0 := by
  unfold Exc; simp

/-! ### The algebraic invariant: honest = small + frame -/

theorem invA (F : Finset S) :
    ∀ n b s c, M.run F n b s c = (M.split Q F n).sm b s c + (M.split Q F n).fr b s c := by
  intro n
  induction n with
  | zero => intro b s c; simp [run, split]
  | succ n ih =>
    intro b' s c
    cases hop : M.prog[n]? with
    | none => rw [M.run_none hop, M.split_none Q hop]; exact ih b' s c
    | some op =>
      rw [M.run_some hop, M.split_some Q hop]
      cases op with
      | new b =>
        simp only [step, sstep]
        split_ifs
        · simp only [aC]; c2
        · exact ih b' s c
      | new2 b =>
        simp only [step, sstep]
        split_ifs
        · simp only [oC]; c2
        · exact ih b' s c
      | cx c0 t =>
        simp only [step, sstep, ih]
        split_ifs <;> c2
      | idle b =>
        simp only [step, sstep, ih]
        split_ifs <;> c2
      | ec s0 b =>
        simp only [step, sstep]
        split_ifs with h1 h2
        · subst h2; simp only [seen, aC]; c2
        · rw [ih b s c]; simp only [aC]; c2
        · exact ih b' s c
      | ec2 s0 b =>
        simp only [step, sstep]
        split_ifs with h1 h2
        · rw [ih b s c]; c2
        · rw [ih b s c]; simp only [oC]; c2
        · exact ih b' s c
      | meas s0 b => exact ih b' s c
      | out s0 b => exact ih b' s c

theorem seen_eq (F : Finset S) (k : ℕ) (x : St B I Cc) (σ : SSt B I Cc)
    (hA : ∀ b s c, x b s c = σ.sm b s c + σ.fr b s c) (op : Op B) (c : Cc) :
    M.seen F k x op c = M.smE Q F k σ op c + M.frE Q F k σ op c := by
  cases op <;> simp only [seen, smE, frE, aC, oC, hA] <;> c2

/-! ### The inner invariant -/

/-- If no reading of the cone of `(b, s)` at column `c` is junk, the frame is in `Nrm` and
the small part is supported on the dirty coordinates of the cone. -/
def InvI (F : Finset S) (n : ℕ) : Prop :=
  ∀ b s c, M.NJ F (cones M.prog n b s) c →
    (M.split Q F n).fr b s c ∈ (M.code s).Nrm ∧
    ∀ i, (M.split Q F n).sm b s c i ≠ 0 → M.Dty F (cones M.prog n b s) c i

theorem invI (hQ : M.Valid Q) (F : Finset S) : ∀ n, M.InvI Q F n := by
  intro n
  induction n with
  | zero =>
    intro b s c _
    exact ⟨by simp [split, AddSubgroup.zero_mem], fun i hi => by simp [split] at hi⟩
  | succ n ih =>
    intro b' s c hNJ
    cases hop : M.prog[n]? with
    | none =>
      rw [cones_none hop] at hNJ ⊢; rw [M.split_none Q hop]; exact ih b' s c hNJ
    | some op =>
      rw [cones_some hop] at hNJ ⊢
      rw [M.split_some Q hop]
      cases op with
      | new b =>
        simp only [cstep, sstep] at hNJ ⊢
        split_ifs at hNJ ⊢ with hb
        · have hr : (M.rd n c, s) ∈ M.Ac ⟨[], [(n, s)], []⟩ c := Ac_slot (q := (n, s)) (by simp)
          have hJ := hNJ _ hr
          exact ⟨hQ.c1_nrm _ _ hJ, fun i hi => Or.inr ⟨_, hr, hQ.c1_dirt _ _ _ hJ hi⟩⟩
        · exact ih b' s c hNJ
      | new2 b =>
        simp only [cstep, sstep] at hNJ ⊢
        split_ifs at hNJ ⊢ with hb
        · have hk : ((n, s) : ℕ × Bool) ∈ (⟨[], [], [(n, s)]⟩ : ICone).k2 := by simp
          have hJ := NJ_k2 hk hNJ
          exact ⟨hQ.c2_nrm _ _ _ hJ, fun i hi => Dty_k2 hk (hQ.c2_dirt _ _ _ _ hJ hi)⟩
        · exact ih b' s c hNJ
      | cx c0 t =>
        simp only [cstep, sstep] at hNJ ⊢
        rw [NJ_app, NJ_app, NJ_app] at hNJ
        obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hNJ
        refine ⟨add_mem (add_mem (ih b' s c h0).1 (ite_mem fun hp => ?_)) (ite_mem fun hp => ?_),
          fun i hi => ?_⟩
        · rw [hp.2]; exact (ih c0 false c (NJ_ite hp h1)).1
        · rw [hp.2]; exact (ih t true c (NJ_ite hp h2)).1
        · rcases add_ne_zero_or hi with hi | hi4
          rcases add_ne_zero_or hi with hi | hi3
          rcases add_ne_zero_or hi with hi | hi2
          rcases add_ne_zero_or hi with hi0 | hi1
          · exact Dty_app_l (Dty_app_l (Dty_app_l ((ih b' s c h0).2 i hi0)))
          · obtain ⟨hp, hv⟩ := ite_ne hi1
            exact Dty_app_l (Dty_app_l (Dty_app_r
              (Dty_ite hp ((ih c0 false c (NJ_ite hp h1)).2 i hv))))
          · obtain ⟨hp, hv⟩ := ite_ne hi2
            exact Dty_app_l (Dty_app_r (Dty_ite hp ((ih t true c (NJ_ite hp h2)).2 i hv)))
          · obtain ⟨hp, hv⟩ := ite_ne hi3
            exact Dty_app_r (Dty_ite (Or.inl hp)
              (Dty_cls (κ := (n, false)) (by simp [ICone.gate]) (flt_ne hv)))
          · obtain ⟨hp, hv⟩ := ite_ne hi4
            exact Dty_app_r (Dty_ite (Or.inr hp)
              (Dty_cls (κ := (n, false)) (by simp [ICone.gate]) (flt_ne hv)))
      | idle b =>
        simp only [cstep, sstep] at hNJ ⊢
        rw [NJ_app] at hNJ
        obtain ⟨h0, h1⟩ := hNJ
        refine ⟨(ih b' s c h0).1, fun i hi => ?_⟩
        rcases add_ne_zero_or hi with hi0 | hi1
        · exact Dty_app_l ((ih b' s c h0).2 i hi0)
        · obtain ⟨hp, hv⟩ := ite_ne hi1
          exact Dty_app_r (Dty_ite hp
            (Dty_cls (κ := (n, false)) (by simp [ICone.gate]) (flt_ne hv)))
      | ec s0 b =>
        simp only [cstep, sstep] at hNJ ⊢
        split_ifs at hNJ ⊢ with hb hs
        · have hr : (M.rd n c, s) ∈ M.Ac ⟨[(n, false), (n, true)], [(n, s)], []⟩ c :=
            Ac_slot (q := (n, s)) (by simp)
          have hJ := hNJ _ hr
          refine ⟨add_mem ((M.code s).d1 _) (hQ.c1_nrm _ _ hJ), fun i hi => ?_⟩
          rcases add_ne_zero_or hi with hi | hi4
          rcases add_ne_zero_or hi with hi | hi3
          rcases add_ne_zero_or hi with hi1 | hi2
          · exact Or.inr ⟨_, hr, hQ.c1_dirt _ _ _ hJ hi1⟩
          · exact Dty_cls (κ := (n, false)) (by simp) (flt_ne hi2)
          · exact Dty_cls (κ := (n, true)) (by simp) (flt_ne hi3)
          · exact Dty_cls (κ := (n, false)) (by simp) (flt_ne hi4)
        · rw [NJ_app] at hNJ
          obtain ⟨h0, h1⟩ := hNJ
          have hr : (M.rd n c, s) ∈ M.Ac ⟨[(n, false)], [(n, s)], []⟩ c :=
            Ac_slot (q := (n, s)) (by simp)
          have hJ := h1 _ hr
          refine ⟨add_mem (ih b s c h0).1 (hQ.c1_nrm _ _ hJ), fun i hi => ?_⟩
          rcases add_ne_zero_or hi with hi | hi3
          rcases add_ne_zero_or hi with hi1 | hi2
          · exact Dty_app_l ((ih b s c h0).2 i hi1)
          · exact Dty_app_r (Or.inr ⟨_, hr, hQ.c1_dirt _ _ _ hJ hi2⟩)
          · exact Dty_app_r (Dty_cls (κ := (n, false)) (by simp) (flt_ne hi3))
        · exact ih b' s c hNJ
      | ec2 s0 b =>
        simp only [cstep, sstep] at hNJ ⊢
        split_ifs at hNJ ⊢ with hb hs
        · rw [NJ_app] at hNJ
          obtain ⟨h0, h1⟩ := hNJ
          refine ⟨add_mem (ih b s c h0).1 (bmul_mem _ (M.code s).lrep_mem), fun i hi => ?_⟩
          rcases add_ne_zero_or hi with hi1 | hi2
          · exact Dty_app_l ((ih b s c h0).2 i hi1)
          · exact Dty_app_r (Dty_cls (κ := (n, false)) (by simp [ICone.gate]) (flt_ne hi2))
        · rw [NJ_app] at hNJ
          obtain ⟨h0, h1⟩ := hNJ
          have hk : ((n, s) : ℕ × Bool) ∈ (⟨[(n, false)], [], [(n, s)]⟩ : ICone).k2 := by simp
          have hJ := NJ_k2 hk h1
          refine ⟨add_mem (ih b s c h0).1 (hQ.c2_nrm _ _ _ hJ), fun i hi => ?_⟩
          rcases add_ne_zero_or hi with hi | hi3
          rcases add_ne_zero_or hi with hi1 | hi2
          · exact Dty_app_l ((ih b s c h0).2 i hi1)
          · exact Dty_app_r (Dty_k2 hk (hQ.c2_dirt _ _ _ _ hJ hi2))
          · exact Dty_app_r (Dty_cls (κ := (n, false)) (by simp) (flt_ne hi3))
        · exact ih b' s c hNJ
      | meas s0 b =>
        simp only [cstep, sstep] at hNJ ⊢; exact ih b' s c hNJ
      | out s0 b =>
        simp only [cstep, sstep] at hNJ ⊢; exact ih b' s c hNJ

/-- At a decoding event with no junk reading in its cone, the frame part of the seen pattern is
in `Nrm` and the small part is supported on the dirty coordinates of the event's cone. -/
theorem event_good (hQ : M.Valid Q) (F : Finset S) (k : ℕ) (hI : M.InvI Q F k) (op : Op B)
    (hev : op.isEv = true) (c : Cc) (hNJ : M.NJ F (econe k (cones M.prog k) op) c) :
    M.frE Q F k (M.split Q F k) op c ∈ (M.code op.sec).Nrm ∧
    ∀ i, M.smE Q F k (M.split Q F k) op c i ≠ 0 → M.Dty F (econe k (cones M.prog k) op) c i := by
  cases op with
  | ec s b =>
    simp only [econe, frE, smE, Op.sec] at hNJ ⊢
    rw [NJ_app] at hNJ
    obtain ⟨h0, h1⟩ := hNJ
    have hr : (M.rd k c, s) ∈ M.Ac ⟨[(k, false), (k, true)], [(k, s)], []⟩ c :=
      Ac_slot (q := (k, s)) (by simp)
    have hJ := h1 _ hr
    refine ⟨add_mem (hQ.c1_nrm _ _ hJ) (hI b s c h0).1, fun i hi => ?_⟩
    rcases add_ne_zero_or hi with hi | hi4
    rcases add_ne_zero_or hi with hi | hi3
    rcases add_ne_zero_or hi with hi1 | hi2
    · exact Dty_app_r (Or.inr ⟨_, hr, hQ.c1_dirt _ _ _ hJ hi1⟩)
    · exact Dty_app_l ((hI b s c h0).2 i hi2)
    · exact Dty_app_r (Dty_cls (κ := (k, false)) (by simp) (flt_ne hi3))
    · exact Dty_app_r (Dty_cls (κ := (k, true)) (by simp) (flt_ne hi4))
  | ec2 s b =>
    simp only [econe, frE, smE, Op.sec] at hNJ ⊢
    rw [NJ_app] at hNJ
    obtain ⟨h0, h1⟩ := hNJ
    have hk : ((k, s) : ℕ × Bool) ∈ (⟨[(k, false), (k, true)], [], [(k, s)]⟩ : ICone).k2 := by
      simp
    have hJ := NJ_k2 hk h1
    refine ⟨add_mem (hQ.c2_nrm _ _ _ hJ) (hI b s c h0).1, fun i hi => ?_⟩
    rcases add_ne_zero_or hi with hi | hi4
    rcases add_ne_zero_or hi with hi | hi3
    rcases add_ne_zero_or hi with hi1 | hi2
    · exact Dty_app_r (Dty_k2 hk (hQ.c2_dirt _ _ _ _ hJ hi1))
    · exact Dty_app_l ((hI b s c h0).2 i hi2)
    · exact Dty_app_r (Dty_cls (κ := (k, false)) (by simp) (flt_ne hi3))
    · exact Dty_app_r (Dty_cls (κ := (k, true)) (by simp) (flt_ne hi4))
  | meas s b =>
    simp only [econe, frE, smE, Op.sec] at hNJ ⊢
    rw [NJ_app] at hNJ
    obtain ⟨h0, h1⟩ := hNJ
    refine ⟨(hI b s c h0).1, fun i hi => ?_⟩
    rcases add_ne_zero_or hi with hi1 | hi2
    · exact Dty_app_l ((hI b s c h0).2 i hi1)
    · exact Dty_app_r (Dty_cls (κ := (k, true)) (by simp) (flt_ne hi2))
  | out s b =>
    simp only [econe, frE, smE, Op.sec] at hNJ ⊢
    exact hI b s c hNJ
  | new b => simp [Op.isEv] at hev
  | new2 b => simp [Op.isEv] at hev
  | cx c0 t => simp [Op.isEv] at hev
  | idle b => simp [Op.isEv] at hev

/-! ### T1: the inner cone theorem -/

/-- **T1 (inner cone theorem).** If the decoder of inner event `(k, c)` fails (does not return
the small part of the pattern it sees), then a reading of the event's cone is junk or more than
`t` coordinates of the cone are dirty (a location of the coordinate is faulty or a reading of
the cone is dirty there). For every adversary and every input satisfying the contracts. -/
theorem T1 (hQ : M.Valid Q) (k : ℕ) (c : Cc) (F : Finset S) (hF : F ∈ M.Fail Q k c) :
    (∃ a ∈ M.Ac (ecOf M.prog k) c, F ∈ M.J1 a) ∨
      (M.code (secAt M.prog k)).t <
        (Closure.dirtSet (M.Lc (ecOf M.prog k) c) (M.Ac (ecOf M.prog k) c) M.D1 F).card := by
  have hF' := (M.mem_Fail Q).mp hF
  by_contra hcon
  push Not at hcon
  obtain ⟨hJ, hle⟩ := hcon
  cases hop : M.prog[k]? with
  | none => simp [ftmAt, hop] at hF'
  | some op =>
    rw [ecOf_some hop] at hJ hle
    simp only [secAt, hop] at hle
    simp only [ftmAt, hop] at hF'
    split_ifs at hF' with hev
    · obtain ⟨hfr, hsm⟩ := M.event_good Q hQ F k (M.invI Q hQ F k) op hev c hJ
      have hseen := M.seen_eq Q F k (M.run F k) (M.split Q F k) (M.invA Q F k) op c
      have hwt : wt (M.smE Q F k (M.split Q F k) op c) ≤ (M.code op.sec).t := by
        refine le_trans (wt_le_of_sub fun i hi => ?_) hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm i hi⟩
      have hdec := (M.code op.sec).dec_split hseen hfr hwt
      apply hF'
      simp only [ftm, hdec]
      exact pi_add_self _
    · exact hF' rfl

/-- **T1 discharges `E_D1`.** For a `TwoLevelC` whose inner events are the pairs `(k, c)`,
whose inner readings are the pairs `(r, s)`, and whose inner fields are those of the model
(with a common inner radius; the reading lists only up to membership, so that e.g. `dedup`
can be used to obtain `E_nodup`), the field `E_D1` of `TwoLevelC.Hyp` / `TreeHypG` holds. -/
theorem E_D1 (hQ : M.Valid Q) {t1 : ℕ} (ht : ∀ s, (M.code s).t = t1) {Q2 Ω : Type*}
    (X : Columns.TwoLevelC S I Cc (ℕ × Cc) (R1 × Bool) Q2 Ω)
    (hLoc : X.Loc1 = fun e => M.Lc (ecOf M.prog e.1) e.2)
    (hanc : ∀ e a, a ∈ X.anc1 e ↔ a ∈ M.Ac (ecOf M.prog e.1) e.2)
    (hFail : X.Fail = fun e => M.Fail Q e.1 e.2) (hJ : X.J1 = M.J1) (hD : X.D1 = M.D1)
    (ht1 : X.t1 = t1) :
    ∀ e, ∀ F ∈ X.Fail e, (∃ a ∈ X.anc1 e, F ∈ X.J1 a) ∨
      X.t1 < (Closure.dirtSet (X.Loc1 e) (X.anc1 e) X.D1 F).card := by
  intro e F hF
  rw [hFail] at hF
  have h := M.T1 Q hQ e.1 e.2 F hF
  rw [ht] at h
  rw [hLoc, hJ, hD, ht1]
  rcases h with ⟨a, ha, hJa⟩ | h
  · exact Or.inl ⟨a, (hanc e a).mpr ha, hJa⟩
  · right
    have heq : Closure.dirtSet (M.Lc (ecOf M.prog e.1) e.2) (X.anc1 e) M.D1 F =
        Closure.dirtSet (M.Lc (ecOf M.prog e.1) e.2) (M.Ac (ecOf M.prog e.1) e.2) M.D1 F := by
      unfold Closure.dirtSet
      apply Finset.filter_congr
      intro i _
      simp only [hanc e]
    rw [heq]; exact h

/-! ### T2: the logical values of the frames -/

/-- logical values of the frames after `n` ops -/
def frL (F : Finset S) (n : ℕ) : B → Bool → Cc → ZMod 2 :=
  fun b s c => (M.code s).L ((M.split Q F n).fr b s c)

/-- the level-2 machine: CX propagates logical values by the CX rule; an inner EC event adds
its failure term `L(dec x_e + small_e)`; `new` starts with `L(c)`; `new2` starts with the
reading's logical vector; `ec2` applies the outer correction, and the other sector receives
the outer reading's logical vector. -/
def lstep (F : Finset S) (k : ℕ) (x : St B I Cc) (σ : SSt B I Cc) (op : Op B)
    (Λ : B → Bool → Cc → ZMod 2) : B → Bool → Cc → ZMod 2 := fun b' s c =>
  match op with
  | .new b => if b' = b then (M.code s).L (M.aC Q F (M.rd k c, s)) else Λ b' s c
  | .new2 b => if b' = b then M.Yv Q F (k, s) c else Λ b' s c
  | .cx c0 t => Λ b' s c + (if b' = t ∧ s = false then Λ c0 false c else 0)
      + (if b' = c0 ∧ s = true then Λ t true c else 0)
  | .idle _ => Λ b' s c
  | .ec s0 b => if b' = b then
      (if s = s0 then Λ b s c + (M.code s).L (M.ftm Q F k x σ (.ec s0 b) c)
       else Λ b s c + (M.code s).L (M.aC Q F (M.rd k c, s)))
      else Λ b' s c
  | .ec2 s0 b => if b' = b then
      (if s = s0 then Λ b s c + (M.code2 s).dec (M.yo F k x (.ec2 s0 b)) c
       else Λ b s c + M.Yv Q F (k, s) c)
      else Λ b' s c
  | .meas _ _ => Λ b' s c
  | .out _ _ => Λ b' s c

/-- `seen + dec seen = frame part + failure term` -/
lemma seen_dec (F : Finset S) (k : ℕ) (op : Op B) (c : Cc) :
    M.seen F k (M.run F k) op c + (M.code op.sec).dec (M.seen F k (M.run F k) op c) =
      M.frE Q F k (M.split Q F k) op c + M.ftm Q F k (M.run F k) (M.split Q F k) op c := by
  have h := M.seen_eq Q F k (M.run F k) (M.split Q F k) (M.invA Q F k) op c
  simp only [ftm]
  generalize (M.code op.sec).dec (M.seen F k (M.run F k) op c) = d
  rw [h]; c2

/-- **T2 (the frames' logical values form a level-2 machine).** -/
theorem T2 (F : Finset S) (n : ℕ) (op : Op B) (hop : M.prog[n]? = some op) :
    M.frL Q F (n + 1) = M.lstep Q F n (M.run F n) (M.split Q F n) op (M.frL Q F n) := by
  funext b' s c
  simp only [frL, M.split_some Q hop]
  cases op with
  | new b => simp only [sstep, lstep, frL]; split_ifs <;> rfl
  | new2 b => simp only [sstep, lstep, frL]; split_ifs <;> rfl
  | cx c0 t =>
    simp only [sstep, lstep, frL]
    cases s <;> by_cases h1 : b' = t <;> by_cases h2 : b' = c0 <;> simp [h1, h2, map_add] <;>
      split_ifs <;> simp
  | idle b => simp only [sstep, lstep, frL]
  | ec s0 b =>
    simp only [sstep, lstep, frL]
    split_ifs with hb hs
    · rw [hs]
      have h := M.seen_dec Q F n (.ec s0 b) c
      simp only [Op.sec, frE] at h
      rw [h]
      have e : M.aC Q F (M.rd n c, s0) + (M.split Q F n).fr b s0 c
          + M.ftm Q F n (M.run F n) (M.split Q F n) (.ec s0 b) c + M.aC Q F (M.rd n c, s0)
          = (M.split Q F n).fr b s0 c + M.ftm Q F n (M.run F n) (M.split Q F n) (.ec s0 b) c := by
        c2
      rw [e, map_add]
    · rw [map_add]
    · rfl
  | ec2 s0 b =>
    simp only [sstep, lstep, frL]
    split_ifs with hb hs
    · rw [map_add, map_bmul, (M.code s).lrep_L, mul_one]
    · rw [map_add]; rfl
    · rfl
  | meas s0 b => simp only [sstep, lstep, frL]
  | out s0 b => simp only [sstep, lstep, frL]

end Model

end ConeSem

#print axioms ConeSem.Model.T1
#print axioms ConeSem.Model.E_D1
#print axioms ConeSem.Model.T2
#print axioms ConeSem.Model.invA
#print axioms ConeSem.Model.invI

end FTQC
