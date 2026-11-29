/-
# Level 2: the bridge for every location of the concatenated circuit

For a located location `p` of macro step `k` of `conc C1`, its local circuit `locCirc p.1` (the
combined template on `m` qubits) and local steps `locSteps`:

* `tickOps_conc`: tick `16 k + j` of `conc C1` is tick `j` of every location of the step;
* `inside_tick`: on the tick, every operation is inside or outside the location's image, and the
  inside ones are its own placed operations;
* `steps_meet`: the correction steps of tick `16 k + j` meeting the image are its own placed steps;
* `loc_bridge`: the corrected frame of `conc C1` on the image follows the local corrected frame
  across the macro step (`bridge`).
-/
import FTQC.Level2.Good2

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ}

/-- the local circuit of a location -/
def locCirc (o : Op n1) : Circuit (ltypeOf o).m :=
  ⟨(ltypeOf o).tpl.map fun tk => tk.map (OpN.loc (ltypeOf o).m)⟩

/-- a template step as a local correction step -/
def locStep (L : LType) (s : CStep) : GStep :=
  { tick := s.tick, keys := s.keys.map fun i => L.rows.getD i [], table := s.table,
    target := (List.range 7).map (s.target + ·), zsec := s.zsec }

/-- the local correction steps of a type -/
def locSteps (L : LType) : List GStep := L.steps.map (locStep L)

/-- the template steps: ticks of the macro step, targets and key rows on local qubits -/
def lstepsOK (L : LType) : Bool :=
  L.steps.all fun s => decide (s.tick < 16) && decide (s.target + 7 ≤ L.m) &&
    s.keys.all fun i => decide (i < L.rows.length) && (L.rows.getD i []).Nodup &&
      (L.rows.getD i []).all (· < L.m)

lemma lsteps_ok (o : Op n1) : lstepsOK (ltypeOf o) = true := by
  cases o
  · exact (by decide : lstepsOK LT_pz = true)
  · exact (by decide : lstepsOK LT_px = true)
  · exact (by decide : lstepsOK LT_cx = true)
  · exact (by decide : lstepsOK LT_id = true)
  · exact (by decide : lstepsOK LT_mz = true)
  · exact (by decide : lstepsOK LT_mx = true)

lemma lsteps_sound (o : Op n1) (s : CStep) (hs : s ∈ (ltypeOf o).steps) :
    s.tick < 16 ∧ s.target + 7 ≤ (ltypeOf o).m ∧ ∀ i ∈ s.keys, i < (ltypeOf o).rows.length ∧
      ((ltypeOf o).rows.getD i []).Nodup ∧ ∀ x ∈ (ltypeOf o).rows.getD i [], x < (ltypeOf o).m := by
  have h := List.all_eq_true.mp (lsteps_ok o) s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 i hi
  exact ⟨h4, by simpa using h5, fun x hx => by simpa using h6 x hx⟩

lemma locSteps_ok (o : Op n1) : ∀ s ∈ locSteps (ltypeOf o), StepOK (ltypeOf o).m s := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  obtain ⟨_, h2, h3⟩ := lsteps_sound o s0 hs0
  refine ⟨fun w hw => ?_, by simp [locStep], fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact ⟨(h3 i hi).2.1, (h3 i hi).2.2⟩
  · simp only [locStep, List.mem_map, List.mem_range] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    omega

/-! ## Ticks -/

variable {N : ℕ} [NeZero N]

lemma getElem_flatMap16 {α β : Type*} (l : List α) (f : α → List β) (hf : ∀ x, (f x).length = 16)
    (k j : ℕ) (hk : k < l.length) (hj : j < 16) (h : 16 * k + j < (l.flatMap f).length) :
    (l.flatMap f)[16 * k + j] = (f l[k])[j]'(by rw [hf]; exact hj) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; exact hj)]
    | succ k =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hl : (f x).length ≤ 16 * (k + 1) + j := by rw [hf]; omega
      rw [List.getElem_append_right hl]
      simp only [hf]
      have e : 16 * (k + 1) + j - 16 = 16 * k + j := by omega
      simp only [e]
      exact ih k (by simpa using hk) (by
        simp only [List.flatMap_cons, List.length_append, hf] at h; omega)

theorem tickOps_conc [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)] (k j : ℕ) (hk : k < C1.ticks.length)
    (hj : j < 16) :
    tickOps (conc C1) (16 * k + j) = ((MLs C1)[k]'(by rw [MLs_length]; exact hk)).flatMap (tickOf j) := by
  have hlen := conc_ticks_length C1
  have hlt : 16 * k + j < (conc C1).ticks.length := by rw [hlen]; omega
  unfold tickOps
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [conc]
  have hf : ∀ insts : List Inst, (macroTicks (N := concN C1) insts).length = 16 := by
    intro insts; simp [macroTicks]
  rw [getElem_flatMap16 _ _ hf k j (by rw [macroInsts_eq, List.length_map, macroLocs_length]; simpa
    [macroList] using hk) hj]
  simp only [macroTicks, List.getElem_map, List.getElem_range]
  simp only [macroInsts_eq, List.getElem_map, List.flatMap_map, instOf, tickOf]
  rfl

/-- **One tick, one location.** -/
theorem inside_tick (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (j : ℕ) :
    (∀ op ∈ (G.flatMap (tickOf j) : List (Op N)), op.Inside (imgOf p) ∨ op.Outside (imgOf p)) ∧
    insideOps (imgOf p) (G.flatMap (tickOf j) : List (Op N)) = tickOf j p := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  constructor
  · intro op hop
    obtain ⟨y, hy, hop⟩ := List.mem_flatMap.mp hop
    rw [hAB] at hy
    rcases List.mem_append.mp hy with h | h
    · exact Or.inr (outside_other G hG A B p hAB y (List.mem_append_left _ h) j op hop)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (inside_own y j op hop)
      · exact Or.inr (outside_other G hG A B p hAB y (List.mem_append_right _ h) j op hop)
  · rw [hAB, List.flatMap_append, List.flatMap_cons]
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

lemma tickOf_eq (p : Op n1 × ℕ) (j : ℕ) :
    (tickOf j p : List (Op N)) = (tickOps (locCirc p.1) j).map (placeOp (mapOf p)) := by
  simp only [tickOf, tickOps, locCirc, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : (ltypeOf p.1).tpl[j]? with _ | tk
  · simp
  · simp only [Option.map_some, Option.getD_some, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hxf : x ∈ (ltypeOf p.1).tpl.flatten :=
      List.mem_flatten.mpr ⟨tk, List.mem_of_getElem? h, hx⟩
    exact toOp_eq_place _ (mapOf p) x ((ok_ops p.1).2 x hxf).1

/-! ## Steps -/

/-- a template step of a located location, placed in macro step `k` -/
def gstepOf (k : ℕ) (p : Op n1 × ℕ) (s : CStep) : GStep :=
  { tick := 16 * k + s.tick
    keys := s.keys.map fun i => ((ltypeOf p.1).rows.getD i []).map fun x => (mapOf p).getD x 0
    table := s.table
    target := (List.range 7).map fun i => (mapOf p).getD (s.target + i) 0
    zsec := s.zsec }

lemma gsteps_eq (C1 : Circuit n1) :
    gsteps C1 = ((MLs C1).zipIdx).flatMap fun pr =>
      pr.1.flatMap fun p => (ltypeOf p.1).steps.map (gstepOf pr.2 p) := by
  unfold gsteps
  rw [macroInsts_eq, List.zipIdx_map, List.flatMap_map]
  congr 1
  funext pr
  obtain ⟨G, i⟩ := pr
  simp only [Function.comp, Prod.map, id, List.flatMap_map]
  rfl

lemma flatMap_zipIdx_single {α β : Type*} (g : α × ℕ → List β) (k : ℕ) :
    ∀ (l : List α) (n : ℕ), (∀ x i, (x, i) ∈ l.zipIdx n → i ≠ k → g (x, i) = []) →
      n ≤ k → (hk : k - n < l.length) → (l.zipIdx n).flatMap g = g (l[k - n], k) := by
  intro l
  induction l with
  | nil => intro n _ _ hk; simp at hk
  | cons x l ih =>
    intro n h hn hk
    rw [List.zipIdx_cons, List.flatMap_cons]
    by_cases hnk : n = k
    · subst hnk
      have : (l.zipIdx (n + 1)).flatMap g = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y hy
        obtain ⟨a, i⟩ := y
        have hi := (List.mem_zipIdx hy).1
        exact h a i (List.mem_cons_of_mem _ hy) (by omega)
      rw [this, List.append_nil]
      simp
    · have hlt : k - (n + 1) < l.length := by simp at hk; omega
      rw [h x n (List.mem_cons_self) hnk, List.nil_append,
        ih (n + 1) (fun y i hy => h y i (List.mem_cons_of_mem _ hy)) (by omega) hlt]
      have e : k - n = (k - (n + 1)) + 1 := by omega
      simp only [e, List.getElem_cons_succ]

lemma gstepOf_place (k : ℕ) (p : Op n1 × ℕ) (s : CStep) :
    gstepOf k p s = placeStep (mapOf p) (16 * k) (locStep (ltypeOf p.1) s) := by
  simp only [gstepOf, placeStep, locStep, List.map_map]
  congr 1
  omega

lemma meets_own (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (k : ℕ) (s : CStep) (hs : s ∈ (ltypeOf p.1).steps) :
    meets (mapOf p) (ltypeOf p.1).m (gstepOf k p s) = true := by
  obtain ⟨_, h2, _⟩ := lsteps_sound p.1 s hs
  simp only [meets, gstepOf, List.any_eq_true, List.mem_map, List.mem_range]
  refine ⟨_, ⟨0, by norm_num, rfl⟩, ?_⟩
  rw [List.take_of_length_le (by rw [mapOf, locMap_length]), List.contains_iff_mem]
  have hl : s.target + 0 < (mapOf p).length := by rw [mapOf, locMap_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem _

lemma meets_other (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (A B : List (Op n1 × ℕ))
    (p : Op n1 × ℕ) (hAB : G = A ++ p :: B) (y : Op n1 × ℕ) (hy : y ∈ A ++ B) (k : ℕ) (s : CStep)
    (hs : s ∈ (ltypeOf y.1).steps) : meets (mapOf p) (ltypeOf p.1).m (gstepOf k y s) = false := by
  obtain ⟨_, h2, _⟩ := lsteps_sound y.1 s hs
  simp only [meets, gstepOf, List.any_eq_false, List.mem_map, List.mem_range]
  rintro _ ⟨i, hi, rfl⟩
  rw [List.take_of_length_le (by rw [mapOf, locMap_length])]
  intro hmem0
  have hmem : (mapOf y).getD (s.target + i) 0 ∈ mapOf p := by simpa using hmem0
  have hl : s.target + i < (mapOf y).length := by rw [mapOf, locMap_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hmem
  exact map_disj G hG A B p hAB y hy _ _ (List.getElem_mem hl) hmem rfl

/-- **The steps of a tick meeting a location.** -/
theorem steps_meet [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)] (k : ℕ)
    (hk : k < C1.ticks.length)
    (hG : DJ (N := concN C1) ((MLs C1)[k]'(by rw [MLs_length]; exact hk)))
    (p : Op n1 × ℕ) (hp : p ∈ (MLs C1)[k]'(by rw [MLs_length]; exact hk)) (j : ℕ) (hj : j < 16) :
    (((gsteps C1).filter fun s => s.tick == 16 * k + j).filter (meets (mapOf p) (ltypeOf p.1).m)) =
      ((locSteps (ltypeOf p.1)).filter fun s => s.tick == j).map
        (placeStep (mapOf p) (16 * k)) := by
  have hkM : k < (MLs C1).length := by rw [MLs_length]; exact hk
  set G := (MLs C1)[k]'hkM
  rw [gsteps_eq, List.filter_flatMap, List.filter_flatMap]
  rw [flatMap_zipIdx_single _ k (MLs C1) 0 ?_ (Nat.zero_le _) (by simpa using hkM)]
  · simp only [Nat.sub_zero]
    rw [List.filter_flatMap, List.filter_flatMap]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
    have hz : ∀ y ∈ A ++ B, (((ltypeOf y.1).steps.map (gstepOf k y)).filter
        (fun s => s.tick == 16 * k + j)).filter (meets (mapOf p) (ltypeOf p.1).m) = [] := by
      intro y hy
      rw [List.filter_eq_nil_iff]
      intro s hs hm
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
      rw [meets_other G hG A B p hAB y hy k s0 hs0] at hm
      exact Bool.noConfusion hm
    rw [show (MLs C1)[k] = G from rfl, hAB, List.flatMap_append, List.flatMap_cons,
      List.flatMap_eq_nil_iff.mpr (fun y hy => hz y (List.mem_append_left _ hy)),
      List.flatMap_eq_nil_iff.mpr (fun y hy => hz y (List.mem_append_right _ hy)),
      List.nil_append, List.append_nil]
    rw [List.filter_eq_self.mpr (fun s hs => by
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
      exact meets_own G hG p hp k s0 hs0)]
    rw [List.filter_map, locSteps, List.filter_map, List.map_map]
    have hf : ((fun s => s.tick == 16 * k + j) ∘ gstepOf k p) =
        ((fun s => s.tick == j) ∘ locStep (ltypeOf p.1)) := by
      funext s; simp [gstepOf, locStep]
    rw [hf]
    refine List.map_congr_left fun s _ => ?_
    exact gstepOf_place k p s
  · intro G' i hmem hik
    rw [List.filter_eq_nil_iff]
    intro s hs _
    rw [List.mem_filter] at hs
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨y, _, hs1⟩ := List.mem_flatMap.mp hs1
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs1
    simp only [beq_iff_eq, gstepOf] at hs2
    have := (lsteps_sound y.1 s0 hs0).1
    omega

lemma goodMap_of_DJ (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G) :
    GoodMap (N := N) (mapOf p) (ltypeOf p.1).m := by
  refine ⟨by rw [mapOf, locMap_length], (List.nodup_flatMap.mp hG.1).1 p hp, fun i hi => ?_⟩
  have hl : i < (mapOf p).length := by rw [mapOf, locMap_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact hG.2 p hp _ (List.getElem_mem hl)

/-- **The bridge for a location.** Across macro step `k`, the corrected frame of `conc C1` on the
image of location `p` follows the local corrected frame of its template. -/
theorem loc_bridge [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)] (k : ℕ)
    (hk : k < C1.ticks.length)
    (hG : DJ (N := concN C1) ((MLs C1)[k]'(by rw [MLs_length]; exact hk)))
    (p : Op n1 × ℕ) (hp : p ∈ (MLs C1)[k]'(by rw [MLs_length]; exact hk))
    (ins : ℕ → Pat (concN C1) × Pat (concN C1)) :
    ∀ j ≤ 16, pullP (mapOf p) (ltypeOf p.1).m (Kproc (conc C1) (gsteps C1) ins (16 * k + j)) =
      KprocFrom (locCirc p.1) (locSteps (ltypeOf p.1))
        (fun j => pullP (mapOf p) (ltypeOf p.1).m (ins (16 * k + j)))
        (pullP (mapOf p) (ltypeOf p.1).m (Kproc (conc C1) (gsteps C1) ins (16 * k))) j :=
  bridge (conc C1) (gsteps C1) ins (locCirc p.1) (locSteps (ltypeOf p.1)) (mapOf p)
    (goodMap_of_DJ _ hG p hp) (locSteps_ok p.1) (gsteps_target_length C1) (16 * k) 16
    (fun j hj => by rw [tickOps_conc C1 k j hk hj]; exact (inside_tick _ hG p hp j).1)
    (fun j hj => by
      rw [tickOps_conc C1 k j hk hj]
      exact (inside_tick _ hG p hp j).2.trans (tickOf_eq p j))
    (fun j hj => steps_meet C1 k hk hG p hp j hj)

end L2

end Q

end FTQC
