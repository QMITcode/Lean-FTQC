/-
Stage 10B, part 1: the raw Steane leaves |0> and |+> as circuits, their honest error
semantics, and the soundness of the location classification (CIRCUIT_NOTES 3.2) by
computation over all fault values.

Errors are tracked relative to the ideal run as an X pattern and a Z pattern on the seven
qubits of the block (`E := Bool → Fin 7 → ZMod 2`, sector `false` = X, `true` = Z). A faulty
location inserts an arbitrary Pauli on the qubits it touches (`V := Bool → Bool → ZMod 2`:
side `false` = the reset qubit / the control, side `true` = the target; then sector). A CX
propagates X control → target and Z target → control. A reset clears the error of its qubit
and then inserts its fault.

Qubit labels. BootLoops builds the leaves for `hx = hz = {0,2,3,4}, {0,1,2,5}, {1,2,3,6}`;
`Pattern.Steane.code` is the Hamming code with the parity checks `{0,2,4,6}, {1,2,5,6},
{3,4,5,6}`. These are the same code up to the qubit permutation
`σ = (0↦2, 1↦5, 2↦6, 3↦4, 4↦0, 5↦1, 6↦3)` (the column of qubit q in BootLoops' check matrix,
read as a binary number, is `σ q + 1`). The circuits below are the BootLoops circuits with
every qubit `q` renamed `σ q`, so that they prepare the |0>, |+> of `Pattern.Steane.code`
(`zero_ideal`, `plus_ideal`).
-/
import Mathlib
import FTQC.Circuit.Pattern

namespace FTQC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Pattern

namespace FactoryInner

/-! ## 1. Errors, operations, propagation -/

/-- an error pattern on one block: sector (`false` = X, `true` = Z) → coordinate → bit -/
abbrev E := Bool → Fin 7 → ZMod 2

/-- the Pauli inserted by a faulty location: side → sector → bit (side `false` = the reset
qubit, the control of a CX, the survivor of a check step; side `true` = the target of a CX, the
partner of a check step) -/
abbrev V := Bool → Bool → ZMod 2

/-- a location of a leaf circuit: a reset (of either basis; the basis does not matter for
error propagation) or a CX `c → t` -/
inductive LOp
  | rst (q : Fin 7)
  | cx (c t : Fin 7)
  deriving DecidableEq

/-- action of the ideal operation on an error present before it -/
def act : LOp → E → E
  | .rst q, e => fun s i => if i = q then 0 else e s i
  | .cx c t, e => fun s i => if s then (if i = c then e true c + e true t else e true i)
      else (if i = t then e false t + e false c else e false i)

/-- the error inserted by a fault of value `u` at the operation (after the ideal operation) -/
def ins : LOp → V → E
  | .rst q, u => fun s i => if i = q then u false s else 0
  | .cx c t, u => fun s i => (if i = c then u false s else 0) + (if i = t then u true s else 0)

lemma act_add (o : LOp) (e e' : E) : act o (e + e') = act o e + act o e' := by
  cases o <;> funext s i <;> cases s <;>
    simp only [act, Pi.add_apply, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring

lemma act_zero (o : LOp) : act o 0 = 0 := by
  cases o <;> funext s i <;> cases s <;>
    simp only [act, Pi.zero_apply, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring

lemma ins_zero (o : LOp) : ins o 0 = 0 := by
  cases o <;> funext s i <;> simp [ins]

/-- propagation of an error through a list of operations -/
def prop : List LOp → E → E
  | [], e => e
  | o :: os, e => prop os (act o e)

lemma prop_add : ∀ (l : List LOp) (e e' : E), prop l (e + e') = prop l e + prop l e'
  | [], _, _ => rfl
  | o :: os, e, e' => by simp only [prop, act_add, prop_add os]

lemma prop_zero : ∀ l : List LOp, prop l 0 = 0
  | [] => rfl
  | o :: os => by simp only [prop, act_zero, prop_zero os]

/-- the honest run: operation number `j + i` of the list `o :: os` gets the fault value
`v (j + i)` (zero = not faulty) -/
def runFrom : List LOp → ℕ → (ℕ → V) → E → E
  | [], _, _, e => e
  | o :: os, j, v, e => runFrom os (j + 1) v (act o e + ins o (v j))

/-- the sum of the propagated effects of the faults -/
def effSum : List LOp → ℕ → (ℕ → V) → E
  | [], _, _ => 0
  | o :: os, j, v => prop os (ins o (v j)) + effSum os (j + 1) v

/-- linearity: the run is the propagated initial error plus the propagated faults -/
lemma runFrom_eq : ∀ (l : List LOp) (j : ℕ) (v : ℕ → V) (e : E),
    runFrom l j v e = prop l e + effSum l j v
  | [], _, _, e => by simp [runFrom, prop, effSum]
  | o :: os, j, v, e => by
    rw [runFrom, runFrom_eq os, prop_add]
    simp only [prop, effSum]
    abel

/-! ## 2. The leaf circuits (CIRCUIT_NOTES 3.2, qubits renamed by `σ`) -/

/-- raw |0>: `RX 2, RX 5, RX 6, R 4, R 0, R 1, R 3` (BootLoops `RX 0..2, R 3..6`), then
`CX 2 4, CX 5 0, CX 6 1 | CX 2 1, CX 5 4, CX 6 0 | CX 2 3, CX 5 1 | CX 6 3`
(BootLoops `CX 0 3, CX 1 4, CX 2 5 | CX 0 5, CX 1 3, CX 2 4 | CX 0 6, CX 1 5 | CX 2 6`). -/
def zeroOps : List LOp :=
  [.rst 2, .rst 5, .rst 6, .rst 4, .rst 0, .rst 1, .rst 3,
   .cx 2 4, .cx 5 0, .cx 6 1, .cx 2 1, .cx 5 4, .cx 6 0, .cx 2 3, .cx 5 1, .cx 6 3]

/-- raw |+>: `R 2, R 5, R 6, RX 4, RX 0, RX 1, RX 3`, then the mirrored CX gates
(BootLoops `CX 3 0, CX 4 1, CX 5 2 | CX 5 0, CX 3 1, CX 4 2 | CX 6 0, CX 5 1 | CX 6 2`). -/
def plusOps : List LOp :=
  [.rst 2, .rst 5, .rst 6, .rst 4, .rst 0, .rst 1, .rst 3,
   .cx 4 2, .cx 0 5, .cx 1 6, .cx 1 2, .cx 4 5, .cx 0 6, .cx 3 2, .cx 1 5, .cx 3 6]

/-- the leaf of kind `kind` (`false` = |0>, `true` = |+>) -/
def leafOps (kind : Bool) : List LOp := if kind then plusOps else zeroOps

/-- the output error of a leaf; location `j < 16` (order of the list) inserts `v j` -/
def leafOut (kind : Bool) (v : ℕ → V) : E := runFrom (leafOps kind) 0 v 0

lemma leafOut_eq (kind : Bool) (v : ℕ → V) : leafOut kind v = effSum (leafOps kind) 0 v := by
  rw [leafOut, runFrom_eq, prop_zero, zero_add]

/-! ## 3. Trivial groups -/

/-- Hamming parity checks -/
def nrmB (x : Fin 7 → ZMod 2) : Bool :=
  decide (x 0 + x 2 + x 4 + x 6 = 0) && decide (x 1 + x 2 + x 5 + x 6 = 0) &&
    decide (x 3 + x 4 + x 5 + x 6 = 0)

/-- Hamming parity checks and total parity -/
def stbB (x : Fin 7 → ZMod 2) : Bool :=
  nrmB x && decide (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0)

lemma nrmB_iff (x : Fin 7 → ZMod 2) : nrmB x = true ↔ x ∈ Steane.Nrm := by
  rw [Steane.mem_Nrm]
  show _ ↔ Steane.synF x = 0
  constructor
  · intro h
    simp only [nrmB, Bool.and_eq_true, decide_eq_true_eq] at h
    funext j
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [nrmB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h0, h1⟩, h2⟩

lemma stbB_iff (x : Fin 7 → ZMod 2) : stbB x = true ↔ x ∈ Steane.Stb := by
  rw [Steane.mem_Stb, ← Steane.mem_Nrm, ← nrmB_iff]
  simp only [stbB, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- The trivial group of sector `s` of the prepared state of kind `kind`
(CIRCUIT_NOTES 3.3 `w_min`): |0> (kind `false`): X patterns modulo `Stb`, Z patterns modulo
`Nrm`; |+> (kind `true`): mirrored. The sector is stabilizer-type iff `kind = s`. -/
def triv (kind s : Bool) : AddSubgroup (Fin 7 → ZMod 2) :=
  if kind = s then Steane.Stb else Steane.Nrm

def trivB (kind s : Bool) (x : Fin 7 → ZMod 2) : Bool := if kind = s then stbB x else nrmB x

lemma trivB_iff (kind s : Bool) (x : Fin 7 → ZMod 2) : trivB kind s x = true ↔ x ∈ triv kind s := by
  unfold trivB triv
  split_ifs
  · exact stbB_iff x
  · exact nrmB_iff x

lemma triv_le_nrm (kind s : Bool) : triv kind s ≤ Steane.Nrm := by
  unfold triv
  split_ifs
  · exact fun x hx => Steane.mem_Nrm.mpr (Steane.mem_Stb.mp hx).1
  · exact le_rfl

lemma triv_stb {kind s : Bool} (h : kind = s) : triv kind s = Steane.Stb := by
  unfold triv; rw [if_pos h]

/-- the minimum weights (`w_min`): exact, by enumeration -/
lemma wt_vec (a0 a1 a2 a3 a4 a5 a6 : ZMod 2) :
    wt (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) =
      (univ.filter (fun i : Fin 7 => (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) i ≠ 0)).card :=
  rfl

lemma vec_eta (x : Fin 7 → ZMod 2) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i; fin_cases i <;> rfl

theorem nrm_wmin_vec : ∀ a0 a1 a2 a3 a4 a5 a6 : ZMod 2,
    nrmB ![a0, a1, a2, a3, a4, a5, a6] = true → (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) ≠ 0 →
      3 ≤ wt (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) := by
  unfold wt supp; decide +kernel

theorem stb_wmin_vec : ∀ a0 a1 a2 a3 a4 a5 a6 : ZMod 2,
    stbB ![a0, a1, a2, a3, a4, a5, a6] = true → (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) ≠ 0 →
      4 ≤ wt (![a0, a1, a2, a3, a4, a5, a6] : Fin 7 → ZMod 2) := by
  unfold wt supp; decide +kernel

/-- `w_min(Nrm) ≥ 3` -/
theorem nrm_wmin (x : Fin 7 → ZMod 2) (hx : x ∈ Steane.Nrm) (h0 : x ≠ 0) : 3 ≤ wt x := by
  rw [vec_eta x] at hx h0 ⊢
  exact nrm_wmin_vec _ _ _ _ _ _ _ ((nrmB_iff _).mpr hx) h0

/-- `w_min(Stb) ≥ 4` -/
theorem stb_wmin (x : Fin 7 → ZMod 2) (hx : x ∈ Steane.Stb) (h0 : x ≠ 0) : 4 ≤ wt x := by
  rw [vec_eta x] at hx h0 ⊢
  exact stb_wmin_vec _ _ _ _ _ _ _ ((stbB_iff _).mpr hx) h0

/-- the minimum weight of the trivial group of a sector: 4 if stabilizer-type, else 3 -/
def wminOf (kind s : Bool) : ℕ := if kind = s then 4 else 3

theorem triv_wmin (kind s : Bool) (x : Fin 7 → ZMod 2) (hx : x ∈ triv kind s) (h0 : x ≠ 0) :
    wminOf kind s ≤ wt x := by
  unfold triv at hx; unfold wminOf
  split_ifs at hx ⊢
  · exact stb_wmin x hx h0
  · exact nrm_wmin x hx h0

/-! ## 4. The ideal outputs (sanity: the circuits prepare the code's |0> and |+>)

The stabilizer generators of the reset state (`Z_q` after `R q`, `X_q` after `RX q`) are
propagated through the CX gates by the same rules as errors. For |0> the three X-type images
lie in `Stb` and are independent (so they span `Stb`, of dimension 3), and the four Z-type
images lie in `Nrm` and are independent (so they span `Nrm`, of dimension 4): the output is
the state whose X-type stabilizers are `Stb` and Z-type stabilizers `Nrm`, i.e. |0> of
`Pattern.Steane.code`. For |+> the same with X and Z exchanged. -/

/-- the single-qubit pattern at `c` -/
def e1 (c : Fin 7) : Fin 7 → ZMod 2 := fun i => if i = c then 1 else 0

/-- generator of reset `j` of a leaf, propagated through the later operations: sector `b`
(`true` = Z) of the reset, on qubit `q` -/
def genOut (l : List LOp) (j : ℕ) (q : Fin 7) (b : Bool) : E :=
  prop (l.drop (j + 1)) (fun s i => if s = b then e1 q i else 0)

theorem zero_ideal :
    let g := fun j q b => genOut zeroOps j q b
    -- resets 0..2 are RX (X-type generators), 3..6 are R (Z-type generators)
    (g 0 2 false true = 0 ∧ g 1 5 false true = 0 ∧ g 2 6 false true = 0) ∧
    (stbB (g 0 2 false false) ∧ stbB (g 1 5 false false) ∧ stbB (g 2 6 false false)) ∧
    (∀ a b c : ZMod 2, (a, b, c) ≠ (0, 0, 0) →
      (fun i => a * g 0 2 false false i + b * g 1 5 false false i + c * g 2 6 false false i) ≠ 0) ∧
    (g 3 4 true false = 0 ∧ g 4 0 true false = 0 ∧ g 5 1 true false = 0 ∧ g 6 3 true false = 0) ∧
    (nrmB (g 3 4 true true) ∧ nrmB (g 4 0 true true) ∧ nrmB (g 5 1 true true) ∧
      nrmB (g 6 3 true true)) ∧
    (∀ a b c d : ZMod 2, (a, b, c, d) ≠ (0, 0, 0, 0) →
      (fun i => a * g 3 4 true true i + b * g 4 0 true true i + c * g 5 1 true true i +
        d * g 6 3 true true i) ≠ 0) := by
  decide +kernel

theorem plus_ideal :
    let g := fun j q b => genOut plusOps j q b
    -- resets 0..2 are R (Z-type generators), 3..6 are RX (X-type generators)
    (g 0 2 true false = 0 ∧ g 1 5 true false = 0 ∧ g 2 6 true false = 0) ∧
    (stbB (g 0 2 true true) ∧ stbB (g 1 5 true true) ∧ stbB (g 2 6 true true)) ∧
    (∀ a b c : ZMod 2, (a, b, c) ≠ (0, 0, 0) →
      (fun i => a * g 0 2 true true i + b * g 1 5 true true i + c * g 2 6 true true i) ≠ 0) ∧
    (g 3 4 false true = 0 ∧ g 4 0 false true = 0 ∧ g 5 1 false true = 0 ∧ g 6 3 false true = 0) ∧
    (nrmB (g 3 4 false false) ∧ nrmB (g 4 0 false false) ∧ nrmB (g 5 1 false false) ∧
      nrmB (g 6 3 false false)) ∧
    (∀ a b c d : ZMod 2, (a, b, c, d) ≠ (0, 0, 0, 0) →
      (fun i => a * g 3 4 false false i + b * g 4 0 false false i + c * g 5 1 false false i +
        d * g 6 3 false false i) ≠ 0) := by
  decide +kernel

/-! ## 5. The classification table (CIRCUIT_NOTES 3.2, coordinates renamed by `σ`) -/

/-- per sector, a location is `none` (no effect modulo the trivial group), `loc c` (every
fault is trivial or equivalent to a single error at `c`) or `junk` -/
inductive Cls
  | none
  | loc (c : Fin 7)
  | junk
  deriving DecidableEq

/-- the column of the stabilizer-type sector (|0> X, |+> Z): BootLoops |0> X column
`none×3, local 3,4,5,6, local 3,4,5, junk×6`, renamed by `σ` -/
def clsS : List Cls :=
  [.none, .none, .none, .loc 4, .loc 0, .loc 1, .loc 3, .loc 4, .loc 0, .loc 1,
   .junk, .junk, .junk, .junk, .junk, .junk]

/-- the column of the normalizer-type sector (|0> Z, |+> X): BootLoops |0> Z column
`local 0,1,2, none×4, local 0,1,2, junk×3, local 0, junk×2`, renamed by `σ` -/
def clsN : List Cls :=
  [.loc 2, .loc 5, .loc 6, .none, .none, .none, .none, .loc 2, .loc 5, .loc 6,
   .junk, .junk, .junk, .loc 2, .junk, .junk]

/-- the class of location `j` of the leaf of kind `kind` in sector `s` (`none` beyond 16) -/
def cls (kind s : Bool) (j : ℕ) : Cls := (if kind = s then clsS else clsN).getD j .none

/-- the check of one location class on one propagated fault effect -/
def okB (kind s : Bool) (cl : Cls) (x : Fin 7 → ZMod 2) : Bool :=
  match cl with
  | .none => trivB kind s x
  | .loc c => trivB kind s x || trivB kind s (x + e1 c)
  | .junk => true

def mkV (a b c d : ZMod 2) : V := fun side s => if side then (if s then d else c) else (if s then b else a)

lemma V_eta (u : V) : u = mkV (u false false) (u false true) (u true false) (u true true) := by
  funext side s; cases side <;> cases s <;> rfl

/-- all 16 fault values -/
def allV : List V :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].flatMap fun c =>
    [0, 1].map fun d => mkV a b c d

lemma mem_allV : ∀ a b c d : ZMod 2, mkV a b c d ∈ allV := by decide

lemma mem_allV' (u : V) : u ∈ allV := by
  rw [V_eta u]; exact mem_allV _ _ _ _

/-- every location of the list (absolute index `j + i`), every fault value: the class is
sound for the propagated effect -/
def allOK (kind s : Bool) : List LOp → ℕ → Prop
  | [], _ => True
  | o :: os, j => (∀ u, okB kind s (cls kind s j) (prop os (ins o u) s) = true) ∧
      allOK kind s os (j + 1)

def allOKB (kind s : Bool) : List LOp → ℕ → Bool
  | [], _ => true
  | o :: os, j => (allV.all fun u => okB kind s (cls kind s j) (prop os (ins o u) s)) &&
      allOKB kind s os (j + 1)

lemma allOK_of_B (kind s : Bool) : ∀ (l : List LOp) (j : ℕ), allOKB kind s l j = true →
    allOK kind s l j
  | [], _, _ => trivial
  | o :: os, j, h => by
    simp only [allOKB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨fun u => h.1 u (mem_allV' u), allOK_of_B kind s os (j + 1) h.2⟩

/-- **The classification table is sound** (by computation over all 16 locations and all 16
fault values of each, in both sectors of both leaves). -/
theorem leaf_tableB : ∀ kind s : Bool, allOKB kind s (leafOps kind) 0 = true := by
  decide +kernel

theorem leaf_table (kind s : Bool) : allOK kind s (leafOps kind) 0 :=
  allOK_of_B kind s _ 0 (leaf_tableB kind s)

/-- the counts of the table: junk-capable locations and locations local at each coordinate -/
theorem cls_counts :
    ((List.range 16).filter (fun j => cls false false j = .junk)).length = 6 ∧
    ((List.range 16).filter (fun j => cls false true j = .junk)).length = 5 ∧
    ((List.range 16).filter (fun j => cls true false j = .junk)).length = 5 ∧
    ((List.range 16).filter (fun j => cls true true j = .junk)).length = 6 ∧
    (∀ c : Fin 7, ((List.range 16).filter (fun j => cls false false j = .loc c)).length ≤ 2) ∧
    (∀ c : Fin 7, ((List.range 16).filter (fun j => cls false true j = .loc c)).length ≤ 3) ∧
    (∀ c : Fin 7, ((List.range 16).filter (fun j => cls true false j = .loc c)).length ≤ 3) ∧
    (∀ c : Fin 7, ((List.range 16).filter (fun j => cls true true j = .loc c)).length ≤ 2) := by
  decide +kernel

lemma cls_ge (kind s : Bool) {j : ℕ} (hj : 16 ≤ j) : cls kind s j = .none := by
  unfold cls
  split_ifs <;> rw [List.getD_eq_default] <;> simp [clsS, clsN] <;> omega

/-! ## 6. Leaf soundness -/

lemma effSum_sound (kind s : Bool) : ∀ (l : List LOp) (j : ℕ) (v : ℕ → V),
    allOK kind s l j → (∀ i, cls kind s i = .junk → v i = 0) →
    ∃ d : Fin 7 → ZMod 2, effSum l j v s + d ∈ triv kind s ∧
      ∀ c, d c ≠ 0 → ∃ i, v i ≠ 0 ∧ cls kind s i = .loc c
  | [], _, _, _, _ => ⟨0, by simp [effSum], fun c h => absurd rfl h⟩
  | o :: os, j, v, hok, hj => by
    obtain ⟨d, hd, hds⟩ := effSum_sound kind s os (j + 1) v hok.2 hj
    have hT := hok.1 (v j)
    set T := prop os (ins o (v j)) s with hTdef
    have hsum : effSum (o :: os) j v s = T + effSum os (j + 1) v s := by
      simp only [effSum, Pi.add_apply, hTdef]
    rw [hsum]
    by_cases hv : v j = 0
    · have hT0 : T = 0 := by rw [hTdef, hv, ins_zero, prop_zero]; rfl
      exact ⟨d, by rw [hT0, zero_add]; exact hd, hds⟩
    · cases hc : cls kind s j with
      | none =>
        rw [hc] at hT
        have hT' := (trivB_iff kind s T).mp hT
        refine ⟨d, ?_, hds⟩
        rw [add_assoc]; exact (triv kind s).add_mem hT' hd
      | junk => exact absurd (hj j hc) hv
      | loc c =>
        rw [hc] at hT
        simp only [okB, Bool.or_eq_true] at hT
        rcases hT with hT | hT
        · refine ⟨d, ?_, hds⟩
          rw [add_assoc]; exact (triv kind s).add_mem ((trivB_iff kind s T).mp hT) hd
        · refine ⟨d + e1 c, ?_, fun c' hc' => ?_⟩
          · have := (triv kind s).add_mem ((trivB_iff kind s _).mp hT) hd
            have e : T + effSum os (j + 1) v s + (d + e1 c) = T + e1 c + (effSum os (j + 1) v s + d) := by
              abel
            rw [e]; exact this
          · rcases add_ne_zero_or hc' with h | h
            · exact hds c' h
            · have : c' = c := by
                by_contra hne; exact h (by simp [e1, hne])
              exact ⟨j, hv, by rw [hc, this]⟩

/-- **Leaf soundness.** If no junk-capable location of sector `s` inserts a fault, the
sector-`s` output of the leaf is a pattern supported on the coordinates `c` at which some
location local at `c` inserts a fault, plus an element of the trivial group. -/
theorem leaf_sound (kind s : Bool) (v : ℕ → V) (hj : ∀ i, cls kind s i = .junk → v i = 0) :
    ∃ d : Fin 7 → ZMod 2, leafOut kind v s + d ∈ triv kind s ∧
      ∀ c, d c ≠ 0 → ∃ i, v i ≠ 0 ∧ cls kind s i = .loc c := by
  rw [leafOut_eq]
  exact effSum_sound kind s _ 0 v (leaf_table kind s) hj

end FactoryInner

#print axioms FactoryInner.leaf_tableB
#print axioms FactoryInner.leaf_sound
#print axioms FactoryInner.zero_ideal
#print axioms FactoryInner.plus_ideal
#print axioms FactoryInner.triv_wmin
#print axioms FactoryInner.cls_counts

end FTQC
