/-
# Level 2: the structure of the concatenated circuit

* `locate`: the ancilla slots of the locations of a level-1 tick; `macroLocs`: of every tick.
  The instances of the concatenated circuit are `instOf` of these located locations
  (`macroInsts_eq`).
* `Mf G`: the operations of the macro step of the located locations `G`, tick by tick.
  `opsOf_conc`: the operations of `conc C1` are the macro steps in order.
* `inside_Mf`: if the maps of the locations of a macro step are jointly without repetition and in
  range, then for each location the operations of the step inside its image are its own placed
  template operations, and every operation is inside or outside that image.
-/
import FTQC.Level2.Phase

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

/-- the slots of the locations of a level-1 tick, from `e` -/
def locate (n1 : ℕ) : ℕ → List (Op n1) → List (Op n1 × ℕ)
  | _, [] => []
  | e, o :: os => (o, e) :: locate n1 (e + nslots o) os

/-- the instance of a located location -/
def instOf (n1 : ℕ) (p : Op n1 × ℕ) : Inst :=
  ((ltypeOf p.1).tpl, (ltypeOf p.1).rows, (ltypeOf p.1).steps, locMap n1 p.2 p.1)

/-- the number of slots of a list of locations -/
def slotsOf : List (Op n1) → ℕ
  | [] => 0
  | o :: os => nslots o + slotsOf os

lemma listInsts_eq (e : ℕ) (os : List (Op n1)) :
    listInsts n1 e os = ((locate n1 e os).map (instOf n1), slotsOf os) := by
  induction os generalizing e with
  | nil => rfl
  | cons o os ih =>
    simp only [listInsts, opInsts, ih, locate, slotsOf, List.map_cons, instOf]
    rfl

/-- the located locations of every macro step, from `e` -/
def macroLocs (n1 : ℕ) : ℕ → List (List (Op n1)) → List (List (Op n1 × ℕ))
  | _, [] => []
  | e, os :: rest => locate n1 e os :: macroLocs n1 (e + slotsOf os) rest

lemma macroInsts_eq (e : ℕ) (L : List (List (Op n1))) :
    (macroInsts n1 e L).1 = (macroLocs n1 e L).map fun G => G.map (instOf n1) := by
  induction L generalizing e with
  | nil => rfl
  | cons os rest ih =>
    simp only [macroInsts, macroLocs, listInsts_eq, List.map_cons, ih]

lemma macroLocs_length (e : ℕ) (L : List (List (Op n1))) : (macroLocs n1 e L).length = L.length := by
  induction L generalizing e with
  | nil => rfl
  | cons os rest ih => simp [macroLocs, ih]

variable {N : ℕ} [NeZero N]

/-- the placed operations of tick `j` of a located location -/
def tickOf (j : ℕ) (p : Op n1 × ℕ) : List (Op N) :=
  ((ltypeOf p.1).tpl.getD j []).map (OpN.toOp (locMap n1 p.2 p.1))

/-- the operations of a macro step -/
def Mf (G : List (Op n1 × ℕ)) : List (Op N) :=
  ((List.range 16).map fun j => G.flatMap (tickOf j)).flatten

lemma macroTicks_eq (G : List (Op n1 × ℕ)) :
    (macroTicks (G.map (instOf n1)) : List (List (Op N))).flatten = Mf G := by
  simp only [macroTicks, Mf, List.flatMap_map, instOf]
  rfl

lemma flatten_flatMap' {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = (l.map fun x => (f x).flatten).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, List.flatten_append, ih]

theorem opsOf_conc (C1 : Circuit n1) [NeZero (concN C1)] :
    opsOf (conc C1) = ((macroLocs n1 0 (macroList C1)).map Mf).flatten := by
  simp only [opsOf, conc]
  rw [flatten_flatMap', macroInsts_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  exact macroTicks_eq G

/-! ## The location data -/

lemma ltypeOf_ok (o : Op n1) : (ltypeOf o).ok = true := by
  cases o
  · exact LT_pz_ok
  · exact LT_px_ok
  · exact LT_cx_ok
  · exact LT_id_ok
  · exact LT_mz_ok
  · exact LT_mx_ok

instance ltypeOf_m_ne (o : Op n1) : NeZero (ltypeOf o).m := by
  cases o
  · exact ⟨(by decide : LT_pz.m ≠ 0)⟩
  · exact ⟨(by decide : LT_px.m ≠ 0)⟩
  · exact ⟨(by decide : LT_cx.m ≠ 0)⟩
  · exact ⟨(by decide : LT_id.m ≠ 0)⟩
  · exact ⟨(by decide : LT_mz.m ≠ 0)⟩
  · exact ⟨(by decide : LT_mx.m ≠ 0)⟩

lemma locMap_length (e : ℕ) (o : Op n1) : (locMap n1 e o).length = (ltypeOf o).m := by
  cases o <;> simp [locMap, ltypeOf, prepMap, slotMap, dataMap, ecMap] <;> rfl

lemma opsOK_sound (L : LType) (h : opsOK L = true) :
    L.tpl.length = 16 ∧ ∀ x ∈ L.tpl.flatten, (∀ i ∈ x.idx, i < L.m) ∧
      ∀ c t, x = .cx c t → c ≠ t := by
  simp only [opsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun x hx => ⟨fun i hi => h.2 x hx |>.1 i hi, fun c t hct => ?_⟩⟩
  have := (h.2 x hx).2
  subst hct
  simpa using this

lemma ok_ops (o : Op n1) : (ltypeOf o).tpl.length = 16 ∧ ∀ x ∈ (ltypeOf o).tpl.flatten,
    (∀ i ∈ x.idx, i < (ltypeOf o).m) ∧ ∀ c t, x = .cx c t → c ≠ t := by
  have h := ltypeOf_ok o
  simp only [LType.ok, Bool.and_eq_true] at h
  exact opsOK_sound _ h.1.1.1.1.1.1.1

/-! ## Inside and outside a location -/

/-- the map of a located location -/
def mapOf (p : Op n1 × ℕ) : List ℕ := locMap n1 p.2 p.1

/-- the image of a located location -/
def imgOf (p : Op n1 × ℕ) : Finset (Fin N) := img (mapOf p) (ltypeOf p.1).m

/-- the maps of a macro step are jointly without repetition and in range -/
def DJ (G : List (Op n1 × ℕ)) : Prop :=
  (G.flatMap mapOf).Nodup ∧ ∀ p ∈ G, ∀ x ∈ mapOf p, x < N

lemma qubits_toOp (mp : List ℕ) (x : OpN) : (x.toOp mp : Op N).qubits = x.idx.map (gat mp) := by
  cases x <;> rfl

lemma gat_val' (mp : List ℕ) (i : ℕ) (hi : i < mp.length) (h : mp[i] < N) :
    (gat mp i : Fin N).val = mp[i] := by
  simp [gat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Nat.mod_eq_of_lt h]

lemma inj_of_DJ (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G) :
    InjOn (N := N) (mapOf p) (ltypeOf p.1).m := by
  apply goodMap_inj
  refine ⟨by rw [mapOf, locMap_length], ?_, fun i hi => ?_⟩
  · exact (List.nodup_flatMap.mp hG.1).1 p hp
  · have hl : i < (mapOf p).length := by rw [mapOf, locMap_length]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact hG.2 p hp _ (List.getElem_mem hl)

/-- the operations of a located location lie in its image -/
lemma inside_own (p : Op n1 × ℕ) (j : ℕ) : ∀ op ∈ (tickOf j p : List (Op N)), op.Inside (imgOf p) := by
  intro op hop q hq
  simp only [tickOf, List.mem_map] at hop
  obtain ⟨x, hx, rfl⟩ := hop
  rw [qubits_toOp, List.mem_map] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  have hxf : x ∈ (ltypeOf p.1).tpl.flatten := by
    rw [List.getD_eq_getElem?_getD] at hx
    rcases h : (ltypeOf p.1).tpl[j]? with _ | tk
    · rw [h] at hx; simp at hx
    · rw [h, Option.getD_some] at hx
      exact List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hx⟩
  have him := ((ok_ops p.1).2 x hxf).1 i hi
  exact Finset.mem_image.mpr ⟨⟨i, him⟩, Finset.mem_univ _, rfl⟩

/-- the operations of another location of the same step lie outside the image -/
lemma outside_other (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (A B : List (Op n1 × ℕ))
    (p : Op n1 × ℕ) (hAB : G = A ++ p :: B) (y : Op n1 × ℕ) (hy : y ∈ A ++ B) (j : ℕ) :
    ∀ op ∈ (tickOf j y : List (Op N)), op.Outside (imgOf p) := by
  intro op hop q hq hqp
  simp only [tickOf, List.mem_map] at hop
  obtain ⟨x, hx, rfl⟩ := hop
  rw [qubits_toOp, List.mem_map] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  obtain ⟨⟨k, hk⟩, _, hk'⟩ := Finset.mem_image.mp hqp
  have hxf : x ∈ (ltypeOf y.1).tpl.flatten := by
    rw [List.getD_eq_getElem?_getD] at hx
    rcases h : (ltypeOf y.1).tpl[j]? with _ | tk
    · rw [h] at hx; simp at hx
    · rw [h, Option.getD_some] at hx
      exact List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hx⟩
  have him := ((ok_ops y.1).2 x hxf).1 i hi
  have hyG : y ∈ G := by rw [hAB]; rcases List.mem_append.mp hy with h | h <;> simp [h]
  have hpG : p ∈ G := by rw [hAB]; simp
  have hly : i < (mapOf y).length := by rw [mapOf, locMap_length]; exact him
  have hlp : k < (mapOf p).length := by rw [mapOf, locMap_length]; exact hk
  have e1 := gat_val' (N := N) (mapOf y) i hly (hG.2 y hyG _ (List.getElem_mem hly))
  have e2 := gat_val' (N := N) (mapOf p) k hlp (hG.2 p hpG _ (List.getElem_mem hlp))
  have heq : (mapOf y)[i] = (mapOf p)[k] := by rw [← e1, ← e2]; exact congrArg Fin.val hk'.symm
  -- the two entries are distinct in the joint list
  have hnd := hG.1
  rw [hAB, List.flatMap_append, List.flatMap_cons] at hnd
  have hm1 : (mapOf y)[i] ∈ (A ++ B).flatMap mapOf := List.mem_flatMap.mpr ⟨y, hy, List.getElem_mem hly⟩
  have hm2 : (mapOf p)[k] ∈ mapOf p := List.getElem_mem hlp
  rw [List.nodup_append, List.nodup_append] at hnd
  rw [List.flatMap_append, List.mem_append] at hm1
  rcases hm1 with h | h
  · exact hnd.2.2 _ h _ (List.mem_append_left _ hm2) heq
  · exact hnd.2.1.2.2 _ hm2 _ h heq.symm

lemma filter_nil_of_outside (Q : Finset (Fin N)) (l : List (Op N))
    (h : ∀ op ∈ l, op.Outside Q) : insideOps Q l = [] := by
  unfold insideOps
  rw [List.filter_eq_nil_iff]
  intro op hop hall
  obtain ⟨q, hq⟩ : ∃ q, q ∈ op.qubits := by cases op <;> simp [Op.qubits]
  exact h op hop q hq (of_decide_eq_true (List.all_eq_true.mp hall q hq))

lemma filter_self_of_inside (Q : Finset (Fin N)) (l : List (Op N))
    (h : ∀ op ∈ l, op.Inside Q) : insideOps Q l = l := by
  simp only [insideOps, List.filter_eq_self, List.all_eq_true, decide_eq_true_eq]
  exact fun op hop q hq => h op hop q hq

lemma range16_getD {α : Type*} (l : List (List α)) (h : l.length = 16) :
    (List.range 16).map (fun j => l.getD j []) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The operations of a step inside a location.** -/
theorem inside_Mf (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G) :
    (∀ op ∈ (Mf G : List (Op N)), op.Inside (imgOf p) ∨ op.Outside (imgOf p)) ∧
    insideOps (imgOf p) (Mf G : List (Op N)) =
      ((ltypeOf p.1).tpl.flatten.map (OpN.loc (ltypeOf p.1).m)).map (placeOp (mapOf p)) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  constructor
  · intro op hop
    simp only [Mf, List.mem_flatten, List.mem_map, List.mem_range] at hop
    obtain ⟨_, ⟨j, _, rfl⟩, hop⟩ := hop
    obtain ⟨y, hy, hop⟩ := List.mem_flatMap.mp hop
    rw [hAB] at hy
    rcases List.mem_append.mp hy with h | h
    · exact Or.inr (outside_other G hG A B p hAB y (List.mem_append_left _ h) j op hop)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (inside_own y j op hop)
      · exact Or.inr (outside_other G hG A B p hAB y (List.mem_append_right _ h) j op hop)
  · have hj : ∀ j, insideOps (imgOf p) ((G.flatMap (tickOf j)) : List (Op N)) = tickOf j p := by
      intro j
      rw [hAB, List.flatMap_append, List.flatMap_cons]
      simp only [insideOps, List.filter_append]
      rw [show (A.flatMap (tickOf j) : List (Op N)).filter _ = [] from
          filter_nil_of_outside _ _ fun op hop => by
            obtain ⟨y, hy, hop⟩ := List.mem_flatMap.mp hop
            exact outside_other G hG A B p hAB y (List.mem_append_left _ hy) j op hop,
        show (B.flatMap (tickOf j) : List (Op N)).filter _ = [] from
          filter_nil_of_outside _ _ fun op hop => by
            obtain ⟨y, hy, hop⟩ := List.mem_flatMap.mp hop
            exact outside_other G hG A B p hAB y (List.mem_append_right _ hy) j op hop,
        show (tickOf j p : List (Op N)).filter _ = tickOf j p from
          filter_self_of_inside _ _ (inside_own p j)]
      simp
    simp only [Mf, insideOps, List.filter_flatten, List.map_map]
    have : ((fun l => List.filter (fun op => op.qubits.all fun q => decide (q ∈ imgOf p)) l) ∘
        fun j => (G.flatMap (tickOf j) : List (Op N))) = fun j => tickOf j p := by
      funext j; exact hj j
    rw [this]
    simp only [tickOf]
    rw [show ((List.range 16).map fun j => ((ltypeOf p.1).tpl.getD j []).map
        (OpN.toOp (locMap n1 p.2 p.1) : OpN → Op N)) =
        ((List.range 16).map fun j => (ltypeOf p.1).tpl.getD j []).map
          (List.map (OpN.toOp (locMap n1 p.2 p.1))) by simp [List.map_map],
      range16_getD _ (ok_ops p.1).1, ← List.map_flatten]
    refine List.map_congr_left fun x hx => ?_
    exact toOp_eq_place _ (mapOf p) x ((ok_ops p.1).2 x hx).1

end L2

end Q

end FTQC
