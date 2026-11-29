/-
# Level 2: error-correction zeroing

The error correction of an output block, run without faults from a slot that has not been touched,
outputs a codeword, whatever the data block holds when it starts. Inside the combined template of a
location, `bridge` applies twice: on the slot over ticks `0..12` (`SA`, with the hook corrections)
and on data and slot over ticks `13..15` (`SB`, with the decoder corrections). The window facts
are decided for each EC part (`ecBridgeOK`); `SB` turns every data block into a codeword
(`SB_code_*`, by enumeration).
-/
import FTQC.Level2.EcSub
import FTQC.Level2.GadgetSound

set_option maxRecDepth 100000

namespace FTQC

namespace Q

namespace L2

open Finset

deriving instance DecidableEq for GStep

instance instDecInside {n : ℕ} (op : Op n) (Q : Finset (Fin n)) : Decidable (op.Inside Q) := by
  unfold Op.Inside; infer_instance

instance instDecOutside {n : ℕ} (op : Op n) (Q : Finset (Fin n)) : Decidable (op.Outside Q) := by
  unfold Op.Outside; infer_instance

/-- the local circuit of a template -/
def locCircL (L : LType) [NeZero L.m] : Circuit L.m :=
  ⟨L.tpl.map fun tk => tk.map (OpN.loc L.m)⟩

lemma tickOps_locCircL (L : LType) [NeZero L.m] (t : ℕ) :
    tickOps (locCircL L) t = (L.tpl.getD t []).map (OpN.loc L.m) := by
  simp only [tickOps, locCircL, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases L.tpl[t]? with _ | tk <;> rfl

/-- **The bitmask frame of any template is its local corrected frame.** -/
theorem mK_soundL (L : LType) [NeZero L.m] (hidx : ∀ x ∈ L.tpl.flatten, ∀ i ∈ x.idx, i < L.m)
    (ins : ℕ → ℕ × ℕ) (v0 : ℕ × ℕ) :
    ∀ t, mPP L.m (mK L ins v0 t) =
      KprocFrom (locCircL L) (locSteps L) (fun j => mPP L.m (ins j)) (mPP L.m v0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mK, KprocFrom]
    rw [← ih, tickOps_locCircL, mprop_sound _ _ (fun op hop => hidx op (by
      rw [List.getD_eq_getElem?_getD] at hop
      rcases h : L.tpl[t]? with _ | tk
      · rw [h] at hop; simp at hop
      · rw [h, Option.getD_some] at hop
        exact List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hop⟩))]
    rw [← mPP_xor2]
    set v' := ((mprop (L.tpl.getD t []) (mK L ins v0 t)).1 ^^^ (ins t).1,
      (mprop (L.tpl.getD t []) (mK L ins v0 t)).2 ^^^ (ins t).2)
    rw [show mPP L.m v' = (toPat L.m v'.1, toPat L.m v'.2) from rfl,
      corrAt_locSteps, show (toPat L.m v'.1, toPat L.m v'.2) = mPP L.m v' from rfl, ← mPP_xor2]

instance : NeZero SA.m := ⟨by decide⟩
instance : NeZero SB.m := ⟨by decide⟩
instance : NeZero LT_pz.m := ⟨by decide⟩
instance : NeZero LT_px.m := ⟨by decide⟩
instance : NeZero LT_cx.m := ⟨by decide⟩
instance : NeZero LT_id.m := ⟨by decide⟩

/-- the slot of an EC part -/
def mapA (s : ℕ) : List ℕ := (List.range 22).map (s + ·)

/-- data block and slot of an EC part -/
def mapB (o s : ℕ) : List ℕ := (List.range 7).map (o + ·) ++ (List.range 22).map (s + ·)

/-- the window facts of an EC part of a template, for `bridge` -/
def ecBridgeOK (L : LType) [NeZero L.m] (o s : ℕ) : Prop :=
  GoodMap (N := L.m) (mapA s) SA.m ∧ GoodMap (N := L.m) (mapB o s) SB.m ∧
  (∀ j < 13, ∀ op ∈ tickOps (locCircL L) (0 + j), op.Inside (img (N := L.m) (mapA s) SA.m) ∨
    op.Outside (img (N := L.m) (mapA s) SA.m)) ∧
  (∀ j < 13, insideOps (img (N := L.m) (mapA s) SA.m) (tickOps (locCircL L) (0 + j)) =
    (tickOps (locCircL SA) j).map (placeOp (mapA s))) ∧
  (∀ j < 13, (((locSteps L).filter fun st => st.tick == 0 + j).filter (meets (mapA s) SA.m)) =
    ((locSteps SA).filter fun st => st.tick == j).map (placeStep (mapA s) 0)) ∧
  (∀ j < 3, ∀ op ∈ tickOps (locCircL L) (13 + j), op.Inside (img (N := L.m) (mapB o s) SB.m) ∨
    op.Outside (img (N := L.m) (mapB o s) SB.m)) ∧
  (∀ j < 3, insideOps (img (N := L.m) (mapB o s) SB.m) (tickOps (locCircL L) (13 + j)) =
    (tickOps (locCircL SB) j).map (placeOp (mapB o s))) ∧
  (∀ j < 3, (((locSteps L).filter fun st => st.tick == 13 + j).filter (meets (mapB o s) SB.m)) =
    ((locSteps SB).filter fun st => st.tick == j).map (placeStep (mapB o s) 13))

instance (L : LType) [NeZero L.m] (o s : ℕ) : Decidable (ecBridgeOK L o s) := by
  unfold ecBridgeOK GoodMap; infer_instance


theorem ec_bridge_pz : ecBridgeOK LT_pz 0 11 := by decide +kernel
theorem ec_bridge_px : ecBridgeOK LT_px 0 11 := by decide +kernel
theorem ec_bridge_cx0 : ecBridgeOK LT_cx 0 14 := by decide +kernel
theorem ec_bridge_cx7 : ecBridgeOK LT_cx 7 36 := by decide +kernel
theorem ec_bridge_id : ecBridgeOK LT_id 0 7 := by decide +kernel

/-- the data block after the syndrome phase is a codeword, for data `x, z` with `x / 8 = hi` -/
def sbCodeOK (hi : ℕ) : Bool :=
  (List.range 8).all fun lo => (List.range 128).all fun z =>
    let v := mK SB (fun _ => (0, 0)) (8 * hi + lo, z) 3
    isCode v.1 && isCode v.2

theorem SB_code_0 : sbCodeOK 0 = true := by decide +kernel
theorem SB_code_1 : sbCodeOK 1 = true := by decide +kernel
theorem SB_code_2 : sbCodeOK 2 = true := by decide +kernel
theorem SB_code_3 : sbCodeOK 3 = true := by decide +kernel
theorem SB_code_4 : sbCodeOK 4 = true := by decide +kernel
theorem SB_code_5 : sbCodeOK 5 = true := by decide +kernel
theorem SB_code_6 : sbCodeOK 6 = true := by decide +kernel
theorem SB_code_7 : sbCodeOK 7 = true := by decide +kernel
theorem SB_code_8 : sbCodeOK 8 = true := by decide +kernel
theorem SB_code_9 : sbCodeOK 9 = true := by decide +kernel
theorem SB_code_10 : sbCodeOK 10 = true := by decide +kernel
theorem SB_code_11 : sbCodeOK 11 = true := by decide +kernel
theorem SB_code_12 : sbCodeOK 12 = true := by decide +kernel
theorem SB_code_13 : sbCodeOK 13 = true := by decide +kernel
theorem SB_code_14 : sbCodeOK 14 = true := by decide +kernel
theorem SB_code_15 : sbCodeOK 15 = true := by decide +kernel

theorem SA_zero : zeroOK SA = true := by decide +kernel

theorem SA_idx : ∀ x ∈ SA.tpl.flatten, ∀ i ∈ x.idx, i < SA.m := by decide +kernel

theorem SB_idx : ∀ x ∈ SB.tpl.flatten, ∀ i ∈ x.idx, i < SB.m := by decide +kernel

theorem SA_steps : ∀ st ∈ locSteps SA, StepOK SA.m st := by
  intro st hst; unfold StepOK; revert st; decide +kernel

theorem SB_steps : ∀ st ∈ locSteps SB, StepOK SB.m st := by
  intro st hst; unfold StepOK; revert st; decide +kernel

end L2

end Q

end FTQC
