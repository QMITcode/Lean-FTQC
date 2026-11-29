/-
# Level 2: the decoded insertion of a location, locally

For the level-1 location `o = (seg C1 t)[i]` and its located instance `p` in macro step `t`:
the decoded level-1 insertion `deltaS C1 σ` at the location, in bitmasks on the location's qubits,
is `mdelta` of the masks of the global corrected frame at the start of the macro step and of the
insertions of the step, both pulled back to the location's local qubits (`delta_local`).
-/
import FTQC.Level2.GadgetSound

namespace FTQC

namespace Q

namespace L2

open Finset

/-! ## Masks of patterns -/

/-- the mask of a pattern on `m` qubits -/
def patBits {m : ℕ} (x : Pat m) : ℕ := ((List.finRange m).map fun i => decide (x i = 1)).foldr Nat.bit 0

/-- the masks of a pattern pair -/
def patMask {m : ℕ} (w : Pat m × Pat m) : ℕ × ℕ := (patBits w.1, patBits w.2)

lemma patBits_bit {m : ℕ} (x : Pat m) (i : ℕ) (hi : i < m) :
    (patBits x).testBit i = decide (x ⟨i, hi⟩ = 1) := by
  unfold patBits
  rw [testBit_foldr_bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  simp [List.getElem_map, List.getElem_finRange]

lemma mPP_patMask {m : ℕ} (w : Pat m × Pat m) : mPP m (patMask w) = w := by
  simp only [mPP, patMask]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp only [toPat, patBits_bit _ _ i.isLt, zb_ite',
    zb_decide]

/-! ## Bits of sums and restrictions -/

variable {n1 : ℕ}

lemma bitsOf_add (qs : List (Fin n1)) (x y : Pat n1) :
    bitsOf qs (x + y) = bitsOf qs x ^^^ bitsOf qs y := by
  unfold bitsOf
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    have : decide ((x + y) q = 1) = xor (decide (x q = 1)) (decide (y q = 1)) := by
      simp only [Pi.add_apply]
      rcases z2_cases (x q) with h | h <;> rcases z2_cases (y q) with h' | h' <;> simp [h, h']
    rw [this]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_bit_zero, Nat.testBit_xor]
    | succ i => simp [Nat.testBit_bit_succ, Nat.testBit_xor]

lemma bitsOf_proj (qs : List (Fin n1)) (x : Pat n1) : bitsOf qs (proj qs.toFinset x) = bitsOf qs x := by
  unfold bitsOf
  congr 1
  exact List.map_congr_left fun q hq => by simp [proj, List.mem_toFinset.mpr hq]

lemma bits2_restrict (o : Op n1) (v : Pat n1 × Pat n1) :
    bits2 o (restrictP o.qubits.toFinset v) = bits2 o v := by
  simp only [bits2, restrictP, bitsOf_proj]

lemma bits2_add (o : Op n1) (x y : Pat n1 × Pat n1) :
    bits2 o (x + y) = pxor (bits2 o x) (bits2 o y) := by
  simp only [bits2, pxor, Prod.fst_add, Prod.snd_add, bitsOf_add]

lemma zb_decide' (b : Bool) : decide (zb b = 1) = b := by cases b <;> rfl

/-! ## The structural facts, bundled -/

/-- the structural facts of a level-1 circuit and its concatenation, all checked for the Bell-pair
check -/
structure L2Facts (C1 : Circuit n1) [NeZero (concN C1)] : Prop where
  hV1 : C1.Valid
  hC1 : CXOk C1
  hPF1 : PrepFirst (opsOf C1)
  hV2 : (conc C1).Valid
  hDJ : ∀ G ∈ MLs C1, DJ (N := concN C1) G
  hPF : PrepFirst (opsOf (conc C1))
  hML : MeasLast (opsOf (conc C1))
  hC2 : CXOk (conc C1)
  hst : stepsOK (conc C1) (gsteps C1) = true
  hbl : blocksOK C1 (conc C1) = true
  htg : targetsOK (conc C1) (gsteps C1) = true

/-! ## Decoded blocks, locally -/

variable {N : ℕ} [NeZero N]

lemma mdec_patMask (blk : List ℕ) (m : ℕ) (X : ℕ × ℕ) (hb : ∀ o ∈ blk, o + 7 ≤ m) :
    mdec blk (patMask (mPP m X)) = mdec blk X := by
  have key : ∀ (x : ℕ) (o : ℕ), o + 7 ≤ m → (patBits (toPat m x)) / 2 ^ o % 128 = x / 2 ^ o % 128 := by
    intro x o ho
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (128 : ℕ) = 2 ^ 7 from rfl]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 7
    · simp only [hi, decide_true, Bool.true_and]
      rw [patBits_bit _ _ (by omega)]
      simp only [toPat]
      by_cases h : x.testBit (i + o) = true <;> simp [h]
    · simp [hi]
  simp only [mdec, mPP, patMask]
  refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;> refine List.map_congr_left fun o ho => ?_ <;>
    rw [key _ o (hb o ho)]

lemma blk_offsets (o : Op n1) : ∀ off ∈ (ltypeOf o).blk, off + 7 ≤ (ltypeOf o).m := by
  intro off hoff
  rw [blk_eq, List.mem_map] at hoff
  obtain ⟨j, hj, rfl⟩ := hoff
  have := nq_le o
  rw [List.mem_range] at hj
  omega

/-- **The decoded cut on a location's qubits.** -/
lemma cut_bits (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (Kx : Pat N × Pat N) :
    bits2 p.1 (rec1 n1 Kx.1, rec1 n1 Kx.2) =
      mdec (ltypeOf p.1).blk (patMask (pullP (mapOf p) (ltypeOf p.1).m Kx)) := by
  have hlen : (ltypeOf p.1).blk.length = p.1.qubits.length := by
    rw [blk_eq, List.length_map, List.length_range, nq_eq]
  have hblock : ∀ (x : Pat N) (j : ℕ) (hj : j < p.1.qubits.length),
      blockbits x (p.1.qubits[j]).val =
        patBits (fun i : Fin (ltypeOf p.1).m => x (gat (mapOf p) i.val)) / 2 ^ (7 * j) % 2 ^ 7 := by
    intro x j hj
    apply mask_eq 7 _ _ (blockbits_lt _ _) (Nat.mod_lt _ (by norm_num))
    intro i hi
    rw [testBit_blockbits _ _ _ hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hlt : i + 7 * j < (ltypeOf p.1).m := by
      have := nq_le p.1; rw [nq_eq] at this; omega
    simp only [hi, decide_true, Bool.true_and]
    rw [patBits_bit _ _ hlt]
    have hl := layout_data p.2 p.1 (i + 7 * j) (by rw [nq_eq]; omega)
    rw [show (i + 7 * j) / 7 = j by omega, qubits_val_lt _ _ hj, show (i + 7 * j) % 7 = i by omega]
      at hl
    have hg : (gat (mapOf p) (i + 7 * j) : Fin N) = Fin.ofNat N (7 * (p.1.qubits[j]).val + i) := by
      simp only [gat, mapOf, hl]
    simp only [hg]
  simp only [bits2, mdec, patMask, pullP]
  refine Prod.ext ?_ ?_ <;> simp only <;> unfold bitsOf <;> congr 1 <;>
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
  all_goals
    have hj : j < p.1.qubits.length := by simpa using h1
    simp only [List.getElem_map, blk_eq, List.getElem_range]
    first
    | (have h : rec1 n1 Kx.1 p.1.qubits[j] = zb (Dec ((patBits fun i : Fin (ltypeOf p.1).m =>
          Kx.1 (gat (mapOf p) i.val)) / 2 ^ (7 * j) % 128)) := by
         simp only [rec1, recBit]; rw [hblock _ j hj]; rfl
       simp only [h, zb_decide'])
    | (have h : rec1 n1 Kx.2 p.1.qubits[j] = zb (Dec ((patBits fun i : Fin (ltypeOf p.1).m =>
          Kx.2 (gat (mapOf p) i.val)) / 2 ^ (7 * j) % 128)) := by
         simp only [rec1, recBit]; rw [hblock _ j hj]; rfl
       simp only [h, zb_decide'])

end L2

end Q

end FTQC
