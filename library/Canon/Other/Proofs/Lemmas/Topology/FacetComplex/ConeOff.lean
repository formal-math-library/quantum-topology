import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.StarList
import Mathlib.Algebra.BigOperators.Field

/-!
# Coning off a full subcomplex

Let the edges from a full subcomplex `K` of a complex to the rest be halved. The points of weight
at least one half off `K` form the part of the subdivision away from `K`, and the others less `K`
are an open collar of the surface of weight one half. So the complement of `K` is the complement
of one vertex in the complex got by coning that surface off.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N v : ℕ} {KM MM : ℕ} {L L' K W : List ℕ} {ops : List (ℕ × List (ℕ × ℚ))}

/-- The level of a vertex: `0` on the subcomplex, one half on the midpoints, `1` elsewhere. -/
def level (KM MM : ℕ) (i : ℕ) : ℚ :=
  if KM.testBit i then 0 else if MM.testBit i then 1 / 2 else 1

/-- The facets after coning off: those away from the subcomplex, and cones over the others. -/
def coneFacets (v KM MM : ℕ) (L' : List ℕ) : List ℕ :=
  L'.filter (fun t => t &&& KM == 0) ++
    (L'.filter fun t => t &&& KM != 0).map fun t => (t &&& MM) ||| 2 ^ v

/-- The computable conditions for coning off: `KM` marks the vertices of the full subcomplex `K`
of `L`, the starrings `ops` lead to `L'` and halve the edges leaving `K`, their new vertices being
marked by `MM`, and `v` is a new vertex. For the position in `L'` of a facet off `K` the table `W`
gives the position of a facet meeting `K` that contains its midpoints. -/
def canConeOff (N v KM MM : ℕ) (L K L' : List ℕ) (ops : List (ℕ × List (ℕ × ℚ))) (W : List ℕ) :
    Bool :=
  decide (v < N) && !KM.testBit v && !MM.testBit v && KM &&& MM == 0 &&
  decide (applyStars N ops L = some L') &&
  ops.all (fun o => decide (level KM MM o.1 = (o.2.map fun e => e.2 * level KM MM e.1).sum)) &&
  L.all (fun t => !t.testBit v && t &&& MM == 0 &&
    (t &&& KM == 0 || K.any fun k => (t &&& KM) &&& k == t &&& KM)) &&
  K.all (fun k => k &&& KM == k) &&
  L'.zipIdx.all (fun p => !p.1.testBit v &&
    if p.1 &&& KM == 0 then p.1 &&& MM == 0 ||
      (L'.getD (W.getD p.2 0) 0 &&& KM != 0 &&
        (p.1 &&& MM) &&& L'.getD (W.getD p.2 0) 0 == p.1 &&& MM)
    else p.1 &&& (KM ||| MM) == p.1)

/-- The weight of a point off the subcomplex. -/
def offWeight (N KM MM : ℕ) (x : ℕ → ℝ) : ℝ := pairing N (fun i => (level KM MM i : ℝ)) x

/-- The weight at the vertex `v` of the cone point given by the off weight. -/
def coneWeight (N KM MM : ℕ) (y : ℕ → ℝ) : ℝ := max 0 (1 - 2 * offWeight N KM MM y)

/-- The factor between a point and the point of weight at least one half on its segment. -/
def rescale (KM : ℕ) (a : ℝ) (i : ℕ) : ℝ := if KM.testBit i then 1 + a else 1 - a

/-- The point without its weight at `v`, normalised. -/
def dropVertex (v : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ := if i = v then 0 else z i / (1 - z v)

/-- The weight `a` added at `v`. -/
def addVertex (v : ℕ) (a : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ := if i = v then a else (1 - a) * x i

/-- The sum of the weights splits by the level. -/
theorem sum_rescale (N KM : ℕ) {MM : ℕ} {y : ℕ → ℝ} {a : ℝ}
    (hy : ∀ i, MM.testBit i → y i = 0) :
    ∑ i ∈ range N, rescale KM a i * y i =
      (1 + a) * ∑ i ∈ range N, y i - 2 * a * offWeight N KM MM y := by
  simp only [offWeight, pairing, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rescale level
  split_ifs with h1 h2
  · push_cast; ring
  · rw [hy i h2]; ring
  · push_cast; ring

/-- The off weight is continuous. -/
theorem continuous_offWeight : Continuous (offWeight N KM MM) := continuous_pairing _

/-- The complement of a full subcomplex is the complement of the cone point after coning off. -/
theorem nonempty_homeomorph_coneOff (h : canConeOff N v KM MM L K L' ops W = true) :
    Nonempty ((realization N (coneFacets v KM MM L') \ realization N [2 ^ v] : Set (ℕ → ℝ)) ≃ₜ
      (realization N L \ realization N K : Set (ℕ → ℝ))) := by
  simp only [canConeOff, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hvN, hvK⟩, hvM⟩, hKM⟩, hops⟩, hinterp⟩, hL⟩, hK⟩, hW⟩ := h
  have hL' : ∀ t ∈ L', t.testBit v = false ∧ (t &&& KM = 0 ∧ (t &&& MM = 0 ∨
      ∃ u ∈ L', u &&& KM ≠ 0 ∧ (t &&& MM) &&& u = t &&& MM) ∨
      t &&& KM ≠ 0 ∧ t &&& (KM ||| MM) = t) := by
    intro t ht
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
    obtain ⟨h1, h2⟩ := hW (t, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
    refine ⟨h1, ?_⟩
    by_cases hA : t &&& KM = 0
    · simp only [hA, if_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
      refine Or.inl ⟨hA, h2.imp_right fun ⟨h3, h4⟩ => ⟨_, ?_, h3, h4⟩⟩
      by_cases hlt : W.getD i 0 < L'.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      · rw [List.getD_eq_default _ _ (not_lt.1 hlt)] at h3
        simp at h3
    · simp only [beq_iff_eq, hA, if_false] at h2
      exact Or.inr ⟨hA, h2⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_applyStars hops
  have hoff : ∀ x : realization N L', offWeight N KM MM (e x : ℕ → ℝ) = offWeight N KM MM x := by
    intro x
    refine he _ (fun o ho => ?_) x
    have := congrArg (Rat.castHom ℝ) (hinterp o ho)
    rw [map_list_sum, List.map_map] at this
    simpa [Function.comp_def] using this
  -- facts on cells
  have bits : ∀ {s t : ℕ}, s &&& t = s → ∀ i, s.testBit i → t.testBit i := fun hst =>
    land_eq_left_iff.1 hst
  have hLM : ∀ y ∈ realization N L, ∀ i, MM.testBit i → y i = 0 := by
    rintro y ⟨t, ht, hy⟩ i hi
    refine hy.2.1 i fun hh => ?_
    have := congrArg (fun n => n.testBit i) (hL t ht).1.2
    simp [hh.2, hi] at this
  have hdisj : ∀ i, MM.testBit i → KM.testBit i = false := fun i hi => by
    have := congrArg (fun n => n.testBit i) hKM
    simpa [hi] using this
  have half : ∀ x ∈ realization N L', (1 / 2 ≤ offWeight N KM MM x → ∃ u,
      (u ∈ coneFacets v KM MM L' ∧ x ∈ cell N u) ∧ x v = 0) ∧
      (offWeight N KM MM x = 1 / 2 → ∃ u, (u ∈ L' ∧ u &&& KM ≠ 0) ∧
        x ∈ cell N (u &&& MM)) := by
    rintro x ⟨t, ht, hx⟩
    have hv0 : x v = 0 := hx.2.1 v fun hh => by simp [(hL' t ht).1] at hh
    have hsplit := hx.2.2
    by_cases hA : t &&& KM = 0
    · have hnoK : ∀ i, KM.testBit i → x i = 0 := fun i hi => hx.2.1 i fun hh => by
        have := congrArg (fun n => n.testBit i) hA
        simp [hh.2, hi] at this
      refine ⟨fun _ => ⟨t, ⟨List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨ht, by simp [hA]⟩)), hx⟩,
        hv0⟩, fun hhalf => ?_⟩
      have hzero : ∀ i, ¬MM.testBit i → x i = 0 := by
        intro i hi
        by_cases hiN : i < N
        · have hsum : ∑ j ∈ range N, (level KM MM j - 1 / 2 : ℝ) * x j = 0 := by
            simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsplit, mul_one]
            exact sub_eq_zero.2 hhalf
          have hnn : ∀ j ∈ range N, 0 ≤ (level KM MM j - 1 / 2 : ℝ) * x j := fun j _ => by
            unfold level
            split_ifs with h1 h2
            · simp [hnoK j h1]
            · push_cast; simp
            · push_cast; linarith [hx.1 j]
          by_cases hiK : KM.testBit i
          · exact hnoK i hiK
          · have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_range.2 hiN)
            simp only [level, if_neg hiK, if_neg hi] at this
            push_cast at this
            linarith
        · exact hx.2.1 i fun hh => hiN hh.1
      have hx' : ∀ i, ¬(i < N ∧ (t &&& MM).testBit i) → x i = 0 := fun i hi => by
        by_cases hm : MM.testBit i
        · exact hx.2.1 i fun hh => hi ⟨hh.1, by simp [hh.2, hm]⟩
        · exact hzero i hm
      rcases ((hL' t ht).2.resolve_right fun hh => hh.1 hA).2 with h0 | ⟨u, hu, huK, hsub⟩
      · exact absurd hsplit (by
          rw [sum_eq_zero fun i _ => hx' i (by simp [h0])]
          exact zero_ne_one)
      · refine ⟨u, ⟨hu, huK⟩, hx.1, fun i hi => hx' i fun hh => hi ⟨hh.1, ?_⟩, hsplit⟩
        have := bits hsub i hh.2
        simp only [Nat.testBit_land, Bool.and_eq_true] at hh ⊢
        exact ⟨this, hh.2.2⟩
    · have hcase := ((hL' t ht).2.resolve_left fun hh => hA hh.1).2
      have hzero : ∀ i, ¬(KM.testBit i ∨ MM.testBit i) → x i = 0 := fun i hi =>
          hx.2.1 i fun hh => by
        have := bits hcase i hh.2
        simp only [Nat.testBit_lor, Bool.or_eq_true] at this
        exact hi this
      have hge : 1 / 2 ≤ offWeight N KM MM x → ∀ i, ¬MM.testBit i → x i = 0 := by
        intro hle i hi
        by_cases hiN : i < N
        · have hnn : ∀ j ∈ range N, 0 ≤ (1 / 2 - level KM MM j : ℝ) * x j := fun j _ => by
            unfold level
            split_ifs with h1 h2
            · push_cast; linarith [hx.1 j]
            · push_cast; simp
            · simp [hzero j (not_or.2 ⟨h1, h2⟩)]
          have hsum : ∑ j ∈ range N, (1 / 2 - level KM MM j : ℝ) * x j ≤ 0 := by
            simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsplit, mul_one]
            exact sub_nonpos.2 hle
          have := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (sum_nonneg hnn)) i
            (Finset.mem_range.2 hiN)
          by_cases hiK : KM.testBit i
          · simp only [level, if_pos hiK] at this
            push_cast at this
            linarith
          · exact hzero i (not_or.2 ⟨hiK, hi⟩)
        · exact hx.2.1 i fun hh => hiN hh.1
      have hcell : 1 / 2 ≤ offWeight N KM MM x → x ∈ cell N (t &&& MM) := fun hle =>
        ⟨hx.1, fun i hi => by
          by_cases hm : MM.testBit i
          · exact hx.2.1 i fun hh => hi ⟨hh.1, by simp [hh.2, hm]⟩
          · exact hge hle i hm, hsplit⟩
      refine ⟨fun hle => ⟨(t &&& MM) ||| 2 ^ v, ⟨?_, hx.1, fun i hi => (hcell hle).2.1 i fun hh =>
        hi ⟨hh.1, by simp [hh.2]⟩, hsplit⟩, hv0⟩, fun hh => ⟨t, ⟨ht, hA⟩, hcell hh.ge⟩⟩
      exact List.mem_append.2 (Or.inr (List.mem_map.2
        ⟨t, List.mem_filter.2 ⟨ht, by simp [hA]⟩, rfl⟩))
  -- forwards
  set C := realization N (coneFacets v KM MM L') \ realization N [2 ^ v]
  set U := realization N L \ realization N K
  have hlt : ∀ z ∈ C, z v < 1 := by
    rintro z ⟨⟨u, hu, hz⟩, hne⟩
    refine lt_of_le_of_ne (hz.2.2 ▸ single_le_sum (fun j _ => hz.1 j) (Finset.mem_range.2 hvN))
      fun h1 => hne ⟨_, List.mem_singleton_self _, hz.1, fun i hi => ?_, hz.2.2⟩
    by_cases hiN : i < N
    · have hiv : i ≠ v := fun e => hi ⟨hiN, by simp [e]⟩
      have hs := hz.2.2
      rw [← add_sum_erase _ _ (Finset.mem_range.2 hvN), h1, add_eq_left] at hs
      exact (sum_eq_zero_iff_of_nonneg fun j _ => hz.1 j).1 hs i
        (Finset.mem_erase.2 ⟨hiv, Finset.mem_range.2 hiN⟩)
    · exact hz.2.1 i fun hh => hiN hh.1
  have hdrop : ∀ z ∈ C, dropVertex v z ∈ realization N L' ∧
      1 / 2 ≤ offWeight N KM MM (dropVertex v z) ∧
      (z v ≠ 0 → offWeight N KM MM (dropVertex v z) = 1 / 2) := by
    intro z hzC
    have h1 : 0 < 1 - z v := sub_pos.2 (hlt z hzC)
    obtain ⟨u, hu, hz⟩ := hzC.1
    have hsum : ∑ i ∈ range N, dropVertex v z i = 1 := by
      have hs := hz.2.2
      rw [← add_sum_erase _ _ (Finset.mem_range.2 hvN)] at hs ⊢
      rw [show dropVertex v z v = 0 from if_pos rfl, zero_add,
        sum_congr rfl fun i hi => (show dropVertex v z i = z i / (1 - z v) from
          if_neg (ne_of_mem_erase hi)), ← Finset.sum_div, div_eq_one_iff_eq h1.ne']
      linarith
    have hnn : ∀ i, 0 ≤ dropVertex v z i := fun i => by
      unfold dropVertex; split_ifs
      exacts [le_rfl, div_nonneg (hz.1 i) h1.le]
    have hsupp : ∀ i, (i ≠ v → z i = 0) → dropVertex v z i = 0 := fun i hi => by
      unfold dropVertex; split_ifs with h
      exacts [rfl, by rw [hi h, zero_div]]
    rcases List.mem_append.1 hu with hA | hB
    · obtain ⟨huL, huK⟩ := List.mem_filter.1 hA
      have hzv : z v = 0 := hz.2.1 v fun hh => by simp [(hL' u huL).1] at hh
      have hle : 1 / 2 ≤ offWeight N KM MM (dropVertex v z) := by
        rw [offWeight, pairing, show (1 / 2 : ℝ) = ∑ i ∈ range N, 1 / 2 * dropVertex v z i by
          rw [← mul_sum, hsum, mul_one]]
        refine sum_le_sum fun i _ => ?_
        unfold level
        split_ifs with h1 h2
        · rw [hsupp i fun _ => hz.2.1 i fun hh => ?_]
          · simp
          · have := congrArg (fun n => n.testBit i) (beq_iff_eq.1 huK)
            simp [hh.2, h1] at this
        · push_cast; exact le_rfl
        · push_cast; linarith [hnn i]
      exact ⟨⟨u, huL, hnn, fun i hi => hsupp i fun _ => hz.2.1 i hi, hsum⟩, hle,
        fun h => absurd hzv h⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hB
      obtain ⟨htL, -⟩ := List.mem_filter.1 ht
      have heq : offWeight N KM MM (dropVertex v z) = 1 / 2 := by
        rw [offWeight, pairing, show (1 / 2 : ℝ) = ∑ i ∈ range N, 1 / 2 * dropVertex v z i by
          rw [← mul_sum, hsum, mul_one]]
        refine sum_congr rfl fun i _ => ?_
        by_cases hm : MM.testBit i
        · simp [level, hm, hdisj i hm]
        · rw [hsupp i fun hiv => hz.2.1 i fun hh => by simp [hm, Ne.symm hiv] at hh]
          simp
      refine ⟨⟨t, htL, hnn, fun i hi => hsupp i fun hiv => hz.2.1 i fun hh => hi ⟨hh.1, ?_⟩,
        hsum⟩, heq.ge, fun _ => heq⟩
      have := hh.2
      simp only [Nat.testBit_lor, Nat.testBit_land, Nat.testBit_two_pow, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_iff, Ne.symm hiv, or_false] at this
      exact this.1
  let fwd : C → ℕ → ℝ := fun z i =>
    rescale KM (z.1 v) i * (e ⟨dropVertex v z.1, (hdrop z.1 z.2).1⟩ : ℕ → ℝ) i
  have hfwd : ∀ z : C, fwd z ∈ U ∧ coneWeight N KM MM (fwd z) = z.1 v ∧
      offWeight N KM MM (fwd z) =
        (1 - z.1 v) * offWeight N KM MM (dropVertex v z.1) := by
    intro z
    have h1 := hlt _ z.2
    obtain ⟨hmem, hle, heq⟩ := hdrop z.1 z.2
    set y : realization N L := e ⟨dropVertex v z.1, hmem⟩ with hy
    have h0 : 0 ≤ z.1 v := let ⟨_, _, hc⟩ := z.2.1; hc.1 v
    have hoffy : offWeight N KM MM (fwd z) =
        (1 - z.1 v) * offWeight N KM MM (dropVertex v z.1) := by
      rw [show offWeight N KM MM (dropVertex v z.1) = offWeight N KM MM (y : ℕ → ℝ) from
        (hoff ⟨_, hmem⟩).symm, offWeight, offWeight, pairing, pairing, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change _ * (rescale KM (z.1 v) i * (y : ℕ → ℝ) i) = _
      unfold rescale
      split_ifs with hk
      · simp [level, hk]
      · ring
    obtain ⟨t, ht, hcell⟩ := y.2
    have hrs : ∀ i, 0 ≤ rescale KM (z.1 v) i := fun i => by
      unfold rescale; split_ifs <;> linarith
    have hsum : ∑ i ∈ range N, fwd z i = 1 := by
      change ∑ i ∈ range N, rescale KM (z.1 v) i * (y : ℕ → ℝ) i = 1
      rw [sum_rescale N KM (hLM _ y.2), hcell.2.2, hy, hoff]
      by_cases hz : z.1 v = 0
      · rw [hz]; ring
      · rw [heq hz]; ring
    refine ⟨⟨⟨t, ht, fun i => mul_nonneg (hrs i) (hcell.1 i), fun i hi => ?_, hsum⟩, ?_⟩, ?_,
      hoffy⟩
    · change _ * (y : ℕ → ℝ) i = 0
      rw [hcell.2.1 i hi, mul_zero]
    · rintro ⟨k, hk, hkc⟩
      have hz0 : offWeight N KM MM (fwd z) = 0 := by
        rw [offWeight, pairing]
        refine sum_eq_zero fun i _ => ?_
        by_cases hi : KM.testBit i
        · simp [level, hi]
        · rw [hkc.2.1 i fun hh => hi (bits (hK k hk) i hh.2), mul_zero]
      rw [hoffy] at hz0
      nlinarith
    · rw [coneWeight, hoffy]
      by_cases hz : z.1 v = 0
      · rw [hz]; exact max_eq_left (by linarith)
      · rw [heq hz, max_eq_right (by linarith)]; ring
  -- backwards
  have hpos : ∀ y ∈ U, 0 < offWeight N KM MM y ∧ ∀ i, 0 ≤ y i := by
    rintro y ⟨⟨t, ht, hy⟩, hnK⟩
    refine ⟨?_, hy.1⟩
    have hnn : ∀ i ∈ range N, 0 ≤ (level KM MM i : ℝ) * y i := fun i _ =>
      mul_nonneg (by unfold level; split_ifs <;> norm_num) (hy.1 i)
    refine lt_of_le_of_ne (sum_nonneg hnn) fun h0 => hnK ?_
    have hz : ∀ i, ¬KM.testBit i → y i = 0 := fun i hi => by
      by_cases hm : MM.testBit i
      · exact hLM y ⟨t, ht, hy⟩ i hm
      by_cases hiN : i < N
      · have := (sum_eq_zero_iff_of_nonneg hnn).1 h0.symm i (Finset.mem_range.2 hiN)
        simpa [level, hi, hm] using this
      · exact hy.2.1 i fun hh => hiN hh.1
    have hsupp : ∀ i, ¬(i < N ∧ (t &&& KM).testBit i) → y i = 0 := fun i hi => by
      by_cases hk : KM.testBit i
      · exact hy.2.1 i fun hh => hi ⟨hh.1, by simp [hh.2, hk]⟩
      · exact hz i hk
    have hfull := (hL t ht).2
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hfull
    rcases hfull with h | ⟨k, hk, hkk⟩
    · exact absurd hy.2.2 (by
        rw [sum_eq_zero fun i _ => hsupp i (by simp [h])]
        exact zero_ne_one)
    · exact ⟨k, hk, hy.1, fun i hi => hsupp i fun hh => hi ⟨hh.1, bits hkk i hh.2⟩, hy.2.2⟩
  have hcw : ∀ y ∈ U, 0 ≤ coneWeight N KM MM y ∧ coneWeight N KM MM y < 1 := fun y hy =>
    ⟨le_max_left _ _, max_lt one_pos (by linarith [(hpos y hy).1])⟩
  have hup : ∀ y ∈ U, (fun i => y i / rescale KM (coneWeight N KM MM y) i) ∈ realization N L ∧
      offWeight N KM MM (fun i => y i / rescale KM (coneWeight N KM MM y) i) =
        offWeight N KM MM y / (1 - coneWeight N KM MM y) := by
    intro y hy
    obtain ⟨ha0, ha1⟩ := hcw y hy
    set a := coneWeight N KM MM y with ha
    have hr : ∀ i, 0 < rescale KM a i := fun i => by unfold rescale; split_ifs <;> linarith
    obtain ⟨t, ht, hc⟩ := hy.1
    have hoff' : offWeight N KM MM (fun i => y i / rescale KM a i) =
        offWeight N KM MM y / (1 - a) := by
      simp only [offWeight, pairing, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      unfold rescale
      split_ifs with hk
      · simp [level, hk]
      · rw [mul_div_assoc]
    refine ⟨⟨t, ht, fun i => div_nonneg (hc.1 i) (hr i).le, fun i hi => by
      simp [hc.2.1 i hi], ?_⟩, hoff'⟩
    have key := sum_rescale N KM (MM := MM) (a := a) (y := fun i => y i / rescale KM a i)
      (fun i hi => by simp [hLM y hy.1 i hi])
    rw [sum_congr rfl fun i _ => mul_div_cancel₀ (y i) (hr i).ne', hc.2.2, hoff'] at key
    set S := ∑ i ∈ range N, y i / rescale KM a i
    have h2 : 2 * a * (offWeight N KM MM y / (1 - a)) = a := by
      rcases eq_or_ne a 0 with hz | hz
      · simp [hz]
      · have h12 : a = 1 - 2 * offWeight N KM MM y := by
          rw [ha, coneWeight] at hz ⊢
          exact max_eq_right (le_of_not_ge fun hle => hz (max_eq_left hle))
        rw [show 1 - a = 2 * offWeight N KM MM y by linarith]
        field_simp [(hpos y hy).1.ne']
    rw [h2] at key
    nlinarith
  let bwd : U → ℕ → ℝ := fun y => addVertex v (coneWeight N KM MM y.1)
    (e.symm ⟨_, (hup y.1 y.2).1⟩ : ℕ → ℝ)
  have hbwd : ∀ y : U, bwd y ∈ C ∧ bwd y v = coneWeight N KM MM y.1 ∧
      dropVertex v (bwd y) = (e.symm ⟨_, (hup y.1 y.2).1⟩ : ℕ → ℝ) := by
    intro y
    obtain ⟨ha0, ha1⟩ := hcw y.1 y.2
    obtain ⟨hmem, hval⟩ := hup y.1 y.2
    set a := coneWeight N KM MM y.1 with ha
    set x := e.symm ⟨_, hmem⟩ with hx
    have hxo : offWeight N KM MM (x : ℕ → ℝ) = offWeight N KM MM y.1 / (1 - a) := by
      rw [← hval, ← hoff x, hx, e.apply_symm_apply]
    have hle : 1 / 2 ≤ offWeight N KM MM (x : ℕ → ℝ) := by
      rw [hxo, le_div_iff₀ (by linarith)]
      have : 1 - 2 * offWeight N KM MM y.1 ≤ a := le_max_right _ _
      linarith
    obtain ⟨u, ⟨hu, hxu⟩, hxv⟩ := (half x x.2).1 hle
    have hv : bwd y v = a := by simp [bwd, addVertex, ha]
    have hdropped : dropVertex v (bwd y) = (x : ℕ → ℝ) := by
      funext i
      simp only [dropVertex, hv]
      split_ifs with hi
      · rw [hi, hxv]
      · simp only [bwd, addVertex, if_neg hi]
        rw [mul_div_assoc, mul_div_cancel₀ _ (by linarith)]
    refine ⟨⟨?_, fun hh => ?_⟩, hv, hdropped⟩
    · have hsum : ∑ i ∈ range N, bwd y i = 1 := by
        have hs := hxu.2.2
        rw [← add_sum_erase _ _ (Finset.mem_range.2 hvN), hxv, zero_add] at hs
        rw [← add_sum_erase _ _ (Finset.mem_range.2 hvN), hv,
          sum_congr rfl fun i hi => (show bwd y i = (1 - a) * (x : ℕ → ℝ) i from
            if_neg (ne_of_mem_erase hi)), ← mul_sum, hs]
        ring
      have hnn : ∀ i, 0 ≤ bwd y i := fun i => by
        simp only [bwd, addVertex]
        split_ifs
        exacts [ha0, mul_nonneg (by linarith) (hxu.1 i)]
      rcases eq_or_ne a 0 with hz | hz
      · refine ⟨u, hu, hnn, fun i hi => ?_, hsum⟩
        simp only [bwd, addVertex]
        split_ifs
        exacts [hz, by rw [hxu.2.1 i hi, mul_zero]]
      · have hhalf : offWeight N KM MM (x : ℕ → ℝ) = 1 / 2 := by
          rw [hxo]
          have h12 : a = 1 - 2 * offWeight N KM MM y.1 := by
            rw [ha, coneWeight] at hz ⊢
            exact max_eq_right (le_of_not_ge fun hle => hz (max_eq_left hle))
          rw [show 1 - a = 2 * offWeight N KM MM y.1 by linarith]
          field_simp [(hpos y.1 y.2).1.ne']
        obtain ⟨t, ⟨ht, htK⟩, hxt⟩ := (half x x.2).2 hhalf
        refine ⟨(t &&& MM) ||| 2 ^ v, List.mem_append.2 (Or.inr (List.mem_map.2
          ⟨t, List.mem_filter.2 ⟨ht, by simp [htK]⟩, rfl⟩)), hnn, fun i hi => ?_, hsum⟩
        simp only [bwd, addVertex]
        split_ifs with hiv
        · exact absurd ⟨hiv ▸ hvN, by simp [hiv]⟩ hi
        · rw [hxt.2.1 i fun h => hi ⟨h.1, by simp [h.2]⟩, mul_zero]
    · obtain ⟨s, hs, hc⟩ := hh
      rw [List.mem_singleton] at hs
      subst hs
      have h1 := hc.2.2
      rw [← add_sum_erase _ _ (Finset.mem_range.2 hvN), hv, sum_eq_zero fun i hi => hc.2.1 i
        fun hh => ne_of_mem_erase hi
          (of_decide_eq_true (Nat.testBit_two_pow.symm.trans hh.2)).symm] at h1
      linarith
  refine ⟨{
    toFun := fun z => ⟨fwd z, (hfwd z).1⟩
    invFun := fun y => ⟨bwd y, (hbwd y).1⟩
    left_inv := fun z => Subtype.ext ?_
    right_inv := fun y => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · obtain ⟨hmem, hw, -⟩ := hfwd z
    have h0 : 0 ≤ z.1 v := let ⟨_, _, hc⟩ := z.2.1; hc.1 v
    have h1 := hlt _ z.2
    have hr : ∀ i, rescale KM (z.1 v) i ≠ 0 := fun i => by
      unfold rescale; split_ifs <;> linarith
    have hz : (e.symm ⟨_, (hup _ hmem).1⟩ : ℕ → ℝ) = dropVertex v z.1 := by
      have : (⟨_, (hup _ hmem).1⟩ : realization N L) = e ⟨_, (hdrop z.1 z.2).1⟩ :=
        Subtype.ext (funext fun i => by simp [fwd, hw, hr i])
      rw [this, e.symm_apply_apply]
    change addVertex v (coneWeight N KM MM (fwd z)) (e.symm ⟨_, (hup _ hmem).1⟩ : ℕ → ℝ) = z.1
    rw [hz, hw]
    funext i
    simp only [addVertex, dropVertex]
    split_ifs with hi
    · rw [hi]
    · rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - z.1 v ≠ 0)]
  · obtain ⟨hmem, hv, hd⟩ := hbwd y
    obtain ⟨ha0, ha1⟩ := hcw y.1 y.2
    have : (⟨dropVertex v (bwd y), (hdrop _ hmem).1⟩ : realization N L') =
        e.symm ⟨_, (hup y.1 y.2).1⟩ := Subtype.ext hd
    funext i
    change rescale KM (bwd y v) i * (e ⟨_, (hdrop _ hmem).1⟩ : ℕ → ℝ) i = y.1 i
    rw [this, e.apply_symm_apply, hv]
    refine mul_div_cancel₀ _ ?_
    unfold rescale; split_ifs <;> linarith
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hd : Continuous fun z : C => dropVertex v z.1 := continuous_pi fun j => by
      unfold dropVertex
      split_ifs
      · exact continuous_const
      · exact ((continuous_apply j).comp continuous_subtype_val).div
          (continuous_const.sub ((continuous_apply v).comp continuous_subtype_val))
          fun z => (sub_pos.2 (hlt _ z.2)).ne'
    refine Continuous.mul ?_ ((continuous_apply i).comp (continuous_subtype_val.comp
      (e.continuous.comp (hd.subtype_mk _))))
    unfold rescale
    split_ifs
    · exact continuous_const.add ((continuous_apply v).comp continuous_subtype_val)
    · exact continuous_const.sub ((continuous_apply v).comp continuous_subtype_val)
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc : Continuous fun y : U => coneWeight N KM MM y.1 :=
      continuous_const.max (continuous_const.sub (continuous_const.mul
        (continuous_offWeight.comp continuous_subtype_val)))
    have hy : Continuous fun y : U => fun j => y.1 j / rescale KM (coneWeight N KM MM y.1) j :=
      continuous_pi fun j => by
        refine ((continuous_apply j).comp continuous_subtype_val).div ?_ fun y => ?_
        · unfold rescale; split_ifs <;> fun_prop
        · obtain ⟨ha0, ha1⟩ := hcw y.1 y.2
          unfold rescale; split_ifs <;> linarith
    change Continuous fun y : U => addVertex v (coneWeight N KM MM y.1)
      (e.symm ⟨_, (hup y.1 y.2).1⟩ : ℕ → ℝ) i
    unfold addVertex
    split_ifs
    · exact hc
    · exact (continuous_const.sub hc).mul ((continuous_apply i).comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (hy.subtype_mk _))))

end Canon.FacetComplex
