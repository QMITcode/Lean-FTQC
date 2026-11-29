/-
# Level 2: the location templates on bitmasks, and their checks

* `mstep`, `mprop`: frame propagation of a pair of bitmasks through local operations;
  `mprop_sound`: it is `propPat` through the operations on `m` qubits (`OpN.loc`).
* `toOp_eq_place`: a local operation placed by a map is `placeOp` of its local version.
* `certOK`: a certificate's input (`certIn`: the encoded level-1 preimage, the listed input-block
  stabilizer generators, the fresh Z mask) propagates to its target.
* `LType.ok`: all of a type's checks (shape, certificates, and coverage of every logical
  output pattern, every output stabilizer generator and every detector row). Decided by the
  kernel for the six types.
-/
import FTQC.Level2.Bridge
import FTQC.Level2.Conc

namespace FTQC

namespace Q

namespace L2

open Finset

/-- the local qubits of a local operation -/
def OpN.idx : OpN → List ℕ
  | .pZ q => [q]
  | .pX q => [q]
  | .cx c t => [c, t]
  | .mZ q => [q]
  | .mX q => [q]

/-- a local operation as an operation on `m` qubits -/
def OpN.loc (m : ℕ) [NeZero m] : OpN → Op m
  | .pZ q => .prepZ (Fin.ofNat m q)
  | .pX q => .prepX (Fin.ofNat m q)
  | .cx c t => .cx (Fin.ofNat m c) (Fin.ofNat m t)
  | .mZ q => .measZ (Fin.ofNat m q)
  | .mX q => .measX (Fin.ofNat m q)

/-- one frame step on bitmasks (X part, Z part), local indices -/
def mstep (v : ℕ × ℕ) : OpN → ℕ × ℕ
  | .cx c t => (if v.1.testBit c then v.1 ^^^ 2 ^ t else v.1,
                if v.2.testBit t then v.2 ^^^ 2 ^ c else v.2)
  | .pX q => (setB v.1 q (v.2.testBit q), setB v.2 q (v.1.testBit q))
  | .mX q => (setB v.1 q (v.2.testBit q), setB v.2 q (v.1.testBit q))
  | _ => v

/-- frame propagation on bitmasks -/
def mprop (ops : List OpN) (v : ℕ × ℕ) : ℕ × ℕ := ops.foldl mstep v

/-- the patterns of a pair of bitmasks -/
def mPP (m : ℕ) (v : ℕ × ℕ) : Pat m × Pat m := (toPat m v.1, toPat m v.2)

lemma mstep_sound (m : ℕ) [NeZero m] (op : OpN) (h : ∀ i ∈ op.idx, i < m) (v : ℕ × ℕ) :
    (op.loc m).fwd (mPP m v) = mPP m (mstep v op) := by
  have e := fwd_toPP (op.loc m) (v.1, v.2, false)
  simp only [toPP] at e
  simp only [mPP]
  rw [e]
  cases op <;> simp only [OpN.idx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;>
    simp [stepN, OpN.loc, mstep, Op.fxN, Op.fzN, Fin.val_ofNat, Nat.mod_eq_of_lt, h]

lemma mprop_sound (m : ℕ) [NeZero m] (ops : List OpN) (h : ∀ op ∈ ops, ∀ i ∈ op.idx, i < m)
    (v : ℕ × ℕ) : propPat (ops.map (OpN.loc m)) (mPP m v) = mPP m (mprop ops v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, propPat_cons, mprop, List.foldl_cons]
    rw [mstep_sound m op (h op (by simp)) v]
    exact ih (fun o ho => h o (by simp [ho])) _

lemma toOp_eq_place {N : ℕ} [NeZero N] (m : ℕ) [NeZero m] (mp : List ℕ) (op : OpN)
    (h : ∀ i ∈ op.idx, i < m) : (op.toOp mp : Op N) = placeOp mp (op.loc m) := by
  cases op <;> simp only [OpN.idx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;>
    simp [OpN.toOp, placeOp, OpN.loc, gq, gat, Fin.val_ofNat, Nat.mod_eq_of_lt, h]

/-! ## Certificates -/

/-- `E(a)`: the all-ones block at offset `blk[i]` for every bit `i` of `a` -/
def encN (blk : List ℕ) (a : ℕ) : ℕ :=
  (blk.zipIdx.map fun p => if a.testBit p.2 then 127 * 2 ^ p.1 else 0).foldl (· ^^^ ·) 0

/-- stabilizer generator `g` of the input blocks `inb`: block `g / 6`; X type for `g % 6 < 3` -/
def genN (inb : List ℕ) (g : ℕ) : ℕ × ℕ :=
  let h := hrows.getD (g % 3) 0 * 2 ^ inb.getD (g / 6) 0
  if g % 6 < 3 then (h, 0) else (0, h)

/-- the sum of a list of generators -/
def gensN (inb : List ℕ) (gs : List ℕ) : ℕ × ℕ :=
  gs.foldl (fun acc g => (acc.1 ^^^ (genN inb g).1, acc.2 ^^^ (genN inb g).2)) (0, 0)

/-- the input of a certificate -/
def certIn (blk inb : List ℕ) (c : LCert) : ℕ × ℕ :=
  (encN blk c.ax ^^^ (gensN inb c.gens).1, encN blk c.az ^^^ (gensN inb c.gens).2 ^^^ c.f)

/-- the mask of a row of local qubits -/
def rowMask (r : List ℕ) : ℕ := r.foldr (fun i m => m ||| 2 ^ i) 0

/-- one certificate: its input propagates to its target; the fresh mask is fresh; the
generators exist -/
def certOK (L : LType) (c : LCert) : Bool :=
  mprop L.tpl.flatten (certIn L.blk L.inb c) == (c.tx, c.tz) && (c.f &&& L.fresh) == c.f &&
    c.gens.all (· < 6 * L.inb.length)

/-- the operations of a type, all on local qubits `< m`, with distinct control and target -/
def opsOK (L : LType) : Bool :=
  L.tpl.length == 16 && L.tpl.flatten.all fun op =>
    op.idx.all (· < L.m) && match op with | .cx c t => c != t | _ => true

/-- every fresh qubit is prepared in the template -/
def freshOK (L : LType) : Bool :=
  (List.range L.m).all fun i => !L.fresh.testBit i || L.tpl.flatten.any fun op =>
    op == .pZ i || op == .pX i

/-- every row lies on measured qubits, without repetition -/
def rowsOK (L : LType) : Bool :=
  L.rows.all fun r => r.Nodup && r.all fun i => decide (i < L.m) && L.tpl.flatten.any fun op =>
    op == .mZ i || op == .mX i

/-- the logical output patterns covered: for every allowed `(bx, bz)` a certificate with target
`E(bx, bz)` and preimage the level-1 preimage -/
def logOK (L : LType) : Bool :=
  (List.range (2 ^ L.nq)).all fun bx => (List.range (2 ^ L.nq)).all fun bz =>
    !((L.kinds &&& 2 != 0 || bx == 0) && (L.kinds &&& 1 != 0 || bz == 0)) ||
    L.certs.any fun c => c.tx == encN L.blk bx && c.tz == encN L.blk bz &&
      (c.ax, c.az) == mprop L.l1 (bx, bz)

/-- the output stabilizer generators covered -/
def stabOK (L : LType) : Bool :=
  L.outb.all fun o => (List.range 6).all fun g =>
    L.certs.any fun c => (c.tx, c.tz) == genN [o] g && c.ax == 0 && c.az == 0

/-- the detector rows covered -/
def rowCovOK (L : LType) : Bool :=
  L.rows.all fun r => L.certs.any fun c => c.tx == 0 && c.tz == rowMask r && c.ax == 0 && c.az == 0

/-- the level-1 operation on masks: in range and an involution -/
def l1OK (L : LType) : Bool :=
  (List.range (2 ^ L.nq)).all fun bx => (List.range (2 ^ L.nq)).all fun bz =>
    let r := mprop L.l1 (bx, bz)
    decide (r.1 < 2 ^ L.nq) && decide (r.2 < 2 ^ L.nq) && mprop L.l1 r == (bx, bz)

/-- **all checks of a type** -/
def LType.ok (L : LType) : Bool :=
  opsOK L && freshOK L && rowsOK L && L.certs.all (certOK L) && logOK L && stabOK L &&
    rowCovOK L && l1OK L

theorem LT_pz_ok : LT_pz.ok = true := by decide +kernel
theorem LT_px_ok : LT_px.ok = true := by decide +kernel
theorem LT_cx_ok : LT_cx.ok = true := by decide +kernel
theorem LT_id_ok : LT_id.ok = true := by decide +kernel
theorem LT_mz_ok : LT_mz.ok = true := by decide +kernel
theorem LT_mx_ok : LT_mx.ok = true := by decide +kernel

end L2

end Q

end FTQC
