/-
# Table decoders on detector values

A decoder program reads detector values (a bitmask `y`, bit `j` = detector `j`). Each step reads
some detector bits, looks the key up in a table, and XORs the table entry into `y` (a Pauli-frame
correction changes the detector values it propagates to; the entries are precomputed). The
output is a list of detector bits of the final `y`, packed into a number.
-/
import Mathlib
import FTQC.Quantum.NonVac

namespace FTQC

namespace Q

/-- one step: the detector bits read, and the table from keys to XOR masks -/
structure DStep where
  reads : List ℕ
  table : List (ℕ × ℕ)
  deriving Repr

/-- the key of a list of detector bits -/
def keyOf (reads : List ℕ) (y : ℕ) : ℕ :=
  (reads.zipIdx.map fun ji => if y.testBit ji.1 then 2 ^ ji.2 else 0).sum

/-- table lookup, default `0` -/
def lookupT (key : ℕ) (table : List (ℕ × ℕ)) : ℕ :=
  ((table.find? fun kv => kv.1 == key).map Prod.snd).getD 0

/-- run a decoder program; return the output bits -/
def runDec (steps : List DStep) (outs : List ℕ) (y : ℕ) : ℕ :=
  keyOf outs (steps.foldl (fun y st => y ^^^ lookupT (keyOf st.reads y) st.table) y)

/-- a computable check that no `cx` has equal control and target -/
def cxOK {n : ℕ} (L : List (Op n)) : Bool :=
  L.all fun op => match op with
    | .cx c t => c != t
    | _ => true

lemma cxOK_sound {n : ℕ} (C : Circuit n) (h : cxOK C.locs = true) : CXOk C := by
  intro op hop c t hct
  unfold cxOK at h
  rw [List.all_eq_true] at h
  have := h op hop
  subst hct
  simpa using this

end Q

end FTQC
