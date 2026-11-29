/-
# Level 2: propagating many patterns at once

A family of patterns indexed by rows `j` is stored transposed: for each qubit `q` a pair of
bitmasks over rows (`X` at `q`, `Z` at `q`), plus a bitmask of signs. One operation updates a few
qubits' masks with whole-row XORs. The masks are kept in a binary trie (`BT`) so that the kernel
can afford a pass over the 105,000 operations of the level-2 circuit.

* `BT.get_set_same`, `BT.get_set_ne`: the trie is a map.
* `tstep_row`: extracting row `j` commutes with one step: row `j` of the stepped family is
  `stepN` of row `j`.
* `titer_row`: the same for a list of operations.
-/
import FTQC.Quantum.DP

namespace FTQC

namespace Q

namespace L2

/-- a complete binary trie of pairs of naturals -/
inductive BT where
  | leaf (v : ℕ × ℕ)
  | node (l r : BT)

namespace BT

/-- read key `k` in a trie of depth `d` (key bits from the least significant) -/
def get : ℕ → BT → ℕ → ℕ × ℕ
  | 0, leaf v, _ => v
  | d + 1, node l r, k => if k % 2 = 0 then get d l (k / 2) else get d r (k / 2)
  | _, _, _ => (0, 0)

/-- write key `k` -/
def set : ℕ → BT → ℕ → (ℕ × ℕ) → BT
  | 0, leaf _, _, v => leaf v
  | d + 1, node l r, k, v => if k % 2 = 0 then node (set d l (k / 2) v) r else node l (set d r (k / 2) v)
  | _, t, _, _ => t

/-- the trie of depth `d` holding `f` -/
def ofFun : (d : ℕ) → (ℕ → ℕ × ℕ) → BT
  | 0, f => leaf (f 0)
  | d + 1, f => node (ofFun d fun k => f (2 * k)) (ofFun d fun k => f (2 * k + 1))

/-- a trie of depth `d` has the right shape -/
def Shaped : ℕ → BT → Prop
  | 0, leaf _ => True
  | d + 1, node l r => Shaped d l ∧ Shaped d r
  | _, _ => False

lemma ofFun_shaped (d : ℕ) (f : ℕ → ℕ × ℕ) : Shaped d (ofFun d f) := by
  induction d generalizing f with
  | zero => trivial
  | succ d ih => exact ⟨ih _, ih _⟩

lemma get_ofFun (d : ℕ) (f : ℕ → ℕ × ℕ) (k : ℕ) (hk : k < 2 ^ d) : get d (ofFun d f) k = f k := by
  induction d generalizing f k with
  | zero => simp at hk; subst hk; rfl
  | succ d ih =>
    simp only [ofFun, get]
    split_ifs with h
    · rw [ih _ _ (by omega)]; congr 1; omega
    · rw [ih _ _ (by omega)]; congr 1; omega

lemma set_shaped (d : ℕ) (t : BT) (ht : Shaped d t) (k : ℕ) (v : ℕ × ℕ) : Shaped d (set d t k v) := by
  induction d generalizing t k with
  | zero => cases t <;> simp_all [Shaped, set]
  | succ d ih =>
    cases t with
    | leaf _ => simp [Shaped] at ht
    | node l r =>
      obtain ⟨hl, hr⟩ := ht
      simp only [set]; split_ifs
      · exact ⟨ih l hl _, hr⟩
      · exact ⟨hl, ih r hr _⟩

lemma get_set (d : ℕ) (t : BT) (ht : Shaped d t) (k k' : ℕ) (hk : k < 2 ^ d) (hk' : k' < 2 ^ d)
    (v : ℕ × ℕ) : get d (set d t k v) k' = if k = k' then v else get d t k' := by
  induction d generalizing t k k' with
  | zero =>
    cases t with
    | leaf _ => simp at hk hk'; subst hk hk'; simp [set, get]
    | node _ _ => simp [Shaped] at ht
  | succ d ih =>
    cases t with
    | leaf _ => simp [Shaped] at ht
    | node l r =>
      obtain ⟨hl, hr⟩ := ht
      simp only [set]
      by_cases h1 : k % 2 = 0 <;> by_cases h2 : k' % 2 = 0
      · simp only [h1, h2, if_true, get]
        rw [ih l hl _ _ (by omega) (by omega)]
        congr 1; apply propext; omega
      · simp only [h1, h2, if_true, if_false, get]
        rw [if_neg (by omega)]
      · simp only [h1, h2, if_true, if_false, get]
        rw [if_neg (by omega)]
      · simp only [h1, h2, if_false, get]
        rw [ih r hr _ _ (by omega) (by omega)]
        congr 1; apply propext; omega

end BT

/-- a transposed family: masks per qubit, and a sign mask -/
structure TF where
  t : BT
  s : ℕ

/-- depth of the tries (`2^15 = 32768` keys) -/
def dep : ℕ := 15

/-- one step on the transposed family -/
def tstep {n : ℕ} (F : TF) (op : Op n) : TF :=
  match op with
  | .cx c t =>
    let xc := (BT.get dep F.t c.val)
    let xt := (BT.get dep F.t t.val)
    let t1 := BT.set dep F.t t.val (xt.1 ^^^ xc.1, xt.2)
    let xc' := BT.get dep t1 c.val
    let xt' := BT.get dep t1 t.val
    ⟨BT.set dep t1 c.val (xc'.1, xc'.2 ^^^ xt'.2), F.s⟩
  | .prepX q =>
    let v := BT.get dep F.t q.val
    ⟨BT.set dep F.t q.val (v.2, v.1), F.s ^^^ (v.1 &&& v.2)⟩
  | .measX q =>
    let v := BT.get dep F.t q.val
    ⟨BT.set dep F.t q.val (v.2, v.1), F.s ^^^ (v.1 &&& v.2)⟩
  | _ => F

/-- iterate -/
def titer {n : ℕ} (ops : List (Op n)) (F : TF) : TF := ops.foldl tstep F

/-- row `j` of a transposed family, as a pair of patterns -/
def rowPat (n : ℕ) (F : TF) (j : ℕ) : Pat n × Pat n :=
  (fun q => zb ((BT.get dep F.t q.val).1.testBit j), fun q => zb ((BT.get dep F.t q.val).2.testBit j))

lemma zb_xor' (a b : Bool) : zb (a ^^ b) = zb a + zb b := zb_xor a b

/-- the trie is well formed and all keys of qubits are in range -/
def TF.Ok (n : ℕ) (F : TF) : Prop := BT.Shaped dep F.t ∧ n ≤ 2 ^ dep

lemma tstep_ok {n : ℕ} (F : TF) (hF : F.Ok n) (op : Op n) : (tstep F op).Ok n := by
  obtain ⟨h1, h2⟩ := hF
  cases op <;> simp only [tstep] <;>
    first
    | exact ⟨BT.set_shaped _ _ (BT.set_shaped _ _ h1 _ _) _ _, h2⟩
    | exact ⟨BT.set_shaped _ _ h1 _ _, h2⟩
    | exact ⟨h1, h2⟩

lemma single_apply' {n : ℕ} (q i : Fin n) : (single q : Pat n) i = if i = q then 1 else 0 := by
  simp [single, Pi.single_apply]

lemma tstep_row {n : ℕ} (F : TF) (hF : F.Ok n) (op : Op n) (hop : ∀ c t, op = .cx c t → c ≠ t)
    (j : ℕ) :
    rowPat n (tstep F op) j = op.fwd (rowPat n F j) ∧
      zb ((tstep F op).s.testBit j) = zb (F.s.testBit j) + op.sg (rowPat n F j).1 (rowPat n F j).2 := by
  obtain ⟨hsh, hn⟩ := hF
  have hk : ∀ q : Fin n, q.val < 2 ^ dep := fun q => lt_of_lt_of_le q.isLt hn
  cases op with
  | cx c t =>
    have hct := hop c t rfl
    have hct' : c.val ≠ t.val := fun h => hct (Fin.ext h)
    set g := BT.get dep F.t with hg
    have hsh1 := BT.set_shaped dep F.t hsh t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)
    have e1 : BT.get dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)) c.val =
        g c.val := by
      rw [BT.get_set _ _ hsh _ _ (hk t) (hk c), if_neg (Ne.symm hct')]
    have e2 : BT.get dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)) t.val =
        ((g t.val).1 ^^^ (g c.val).1, (g t.val).2) := by
      rw [BT.get_set _ _ hsh _ _ (hk t) (hk t), if_pos rfl]
    have eget : ∀ i : Fin n, BT.get dep (tstep F (.cx c t)).t i.val =
        if i = c then ((g c.val).1, (g c.val).2 ^^^ (g t.val).2)
        else if i = t then ((g t.val).1 ^^^ (g c.val).1, (g t.val).2) else g i.val := by
      intro i
      show BT.get dep (BT.set dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2))
        c.val ((BT.get dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)) c.val).1,
        (BT.get dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)) c.val).2 ^^^
        (BT.get dep (BT.set dep F.t t.val ((g t.val).1 ^^^ (g c.val).1, (g t.val).2)) t.val).2))
        i.val = _
      rw [e1, e2, BT.get_set _ _ hsh1 _ _ (hk c) (hk i), BT.get_set _ _ hsh _ _ (hk t) (hk i)]
      by_cases hi : i = c
      · subst hi; simp
      · have h1 : c.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        by_cases ht : i = t
        · subst ht; simp [h1, hi]
        · have h2 : t.val ≠ i.val := fun h => ht (Fin.ext h.symm)
          simp [h1, h2, hi, ht, hg]
    refine ⟨Prod.ext ?_ ?_, by simp [tstep, Op.sg]⟩
    · funext i
      simp only [rowPat, Op.fwd, Op.fx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, single_apply']
      rw [eget]
      by_cases hi : i = c
      · subst hi; simp [hct, hg]
      · by_cases ht : i = t
        · subst ht; simp [hi, Nat.testBit_xor, zb_xor', hg]
        · simp [hi, ht, hg]
    · funext i
      simp only [rowPat, Op.fwd, Op.fz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, single_apply']
      rw [eget]
      by_cases hi : i = c
      · subst hi; simp [Nat.testBit_xor, zb_xor', hg]
      · by_cases ht : i = t
        · subst ht; simp [hi, hg]
        · simp [hi, ht, hg]
  | prepX q =>
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · funext i
      simp only [rowPat, tstep, Op.fwd, Op.fx]
      rw [BT.get_set _ _ hsh _ _ (hk q) (hk i)]
      by_cases hi : i = q
      · subst hi; simp
      · have : q.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [this, Function.update_of_ne hi]
    · funext i
      simp only [rowPat, tstep, Op.fwd, Op.fz]
      rw [BT.get_set _ _ hsh _ _ (hk q) (hk i)]
      by_cases hi : i = q
      · subst hi; simp
      · have : q.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [this, Function.update_of_ne hi]
    · simp only [tstep, Op.sg, rowPat, Nat.testBit_xor, Nat.testBit_and, zb_xor']
      congr 1
      cases (BT.get dep F.t q.val).1.testBit j <;> cases (BT.get dep F.t q.val).2.testBit j <;> rfl
  | measX q =>
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · funext i
      simp only [rowPat, tstep, Op.fwd, Op.fx]
      rw [BT.get_set _ _ hsh _ _ (hk q) (hk i)]
      by_cases hi : i = q
      · subst hi; simp
      · have : q.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [this, Function.update_of_ne hi]
    · funext i
      simp only [rowPat, tstep, Op.fwd, Op.fz]
      rw [BT.get_set _ _ hsh _ _ (hk q) (hk i)]
      by_cases hi : i = q
      · subst hi; simp
      · have : q.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [this, Function.update_of_ne hi]
    · simp only [tstep, Op.sg, rowPat, Nat.testBit_xor, Nat.testBit_and, zb_xor']
      congr 1
      cases (BT.get dep F.t q.val).1.testBit j <;> cases (BT.get dep F.t q.val).2.testBit j <;> rfl
  | prepZ q => simp [tstep, Op.fwd, Op.fx, Op.fz, Op.sg]
  | idle q => simp [tstep, Op.fwd, Op.fx, Op.fz, Op.sg]
  | measZ q => simp [tstep, Op.fwd, Op.fx, Op.fz, Op.sg]

/-- **Rows of the transposed pass are frames.** For a circuit whose CX gates have distinct
control and target, row `j` after the first `k` locations is the frame, without insertions, of
row `j` at the start; and its sign bit is the phase. -/
theorem titer_frame {n : ℕ} (C : Circuit n) (hC : CXOk C) (F : TF) (hF : F.Ok n) (j : ℕ) :
    ∀ k ≤ C.locs.length,
      rowPat n (titer (C.locs.take k) F) j = frame C (fun _ => 0) (rowPat n F j) k ∧
      zb ((titer (C.locs.take k) F).s.testBit j) =
        zb (F.s.testBit j) + phase C (fun _ => 0) (rowPat n F j) k ∧
      (titer (C.locs.take k) F).Ok n := by
  intro k hk
  induction k with
  | zero => simp [titer, frame, phase, hF]
  | succ k ih =>
    have hlt : k < C.locs.length := by omega
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have htake : C.locs.take (k + 1) = C.locs.take k ++ [C.locs.get ⟨k, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hop : ∀ c t, C.locs.get ⟨k, hlt⟩ = .cx c t → c ≠ t :=
      fun c t h => hC _ (List.get_mem _ _) c t h
    obtain ⟨s1, s2⟩ := tstep_row _ i3 _ hop j
    rw [htake]
    simp only [titer, List.foldl_append, List.foldl_cons, List.foldl_nil] at i1 i2 i3 s1 s2 ⊢
    refine ⟨?_, ?_, tstep_ok _ i3 _⟩
    · rw [s1, i1]; simp only [frame, hlt, dif_pos, Pi.zero_apply, zero_add]
    · rw [s2, i2, i1]; simp only [phase, hlt, dif_pos, Pi.zero_apply, Prod.snd_zero, dot_zero_left,
        add_zero]; ring

/-! ## A forcing pass for the kernel -/

/-- the entries an operation changes, compared with themselves: evaluating this forces them -/
def touchedOK {n : ℕ} (F : TF) (op : Op n) : Bool :=
  match op with
  | .cx c t => BT.get dep F.t c.val == BT.get dep F.t c.val &&
      BT.get dep F.t t.val == BT.get dep F.t t.val
  | .prepX q => BT.get dep F.t q.val == BT.get dep F.t q.val && F.s == F.s
  | .measX q => BT.get dep F.t q.val == BT.get dep F.t q.val && F.s == F.s
  | _ => true

/-- the pass, written so that the kernel evaluates every step before the next -/
def titerF {n : ℕ} : List (Op n) → TF → TF
  | [], F => F
  | op :: ops, F =>
    let F' := tstep F op
    if touchedOK F' op then titerF ops F' else titerF ops F'

theorem titerF_eq {n : ℕ} (ops : List (Op n)) (F : TF) : titerF ops F = titer ops F := by
  induction ops generalizing F with
  | nil => rfl
  | cons op ops ih => simp only [titerF, titer, List.foldl_cons]; split <;> exact ih _

end L2

end Q

end FTQC
