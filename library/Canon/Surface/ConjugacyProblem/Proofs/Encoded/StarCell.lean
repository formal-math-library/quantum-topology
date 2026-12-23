/-
The cells around the vertices of a listed surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Coordinates
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Discs

/-!
# The cells around the vertices of a listed surface

The triangles at a vertex `v` form a disc of triangles.  The height `cellHeight v` is at most one
where the coordinate at `v` is largest and another one is at most one sixth; it is linear on the
rays from `v`, so shrinking along them carries the star onto that cell, which is then a disc.

## Main definitions

* `NormalSurfaces.Conjugacy.cellHeight`: the height.
* `NormalSurfaces.Conjugacy.starShrink`: the shrinking of the star.
* `NormalSurfaces.Conjugacy.IsBoundarySide`: a side of a triangle that no other triangle shares.

## Main results

* `NormalSurfaces.Conjugacy.exists_star_cell`: the cell as a disc.
-/

open Set Metric Topology Canon Canon.TriangleSurface

namespace NormalSurfaces.Conjugacy

/-- Triangles through one vertex that are joined and at most two at an edge form a disc. -/
theorem isDisc_of_forall_mem {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {v : α}
    (h3 : ∀ t ∈ T, t.card = 3) (hv : ∀ t ∈ T, v ∈ t) (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    (hconn : TriangleSurface.IsConnected T) : TriangleSurface.IsDisc T := by
  obtain ⟨t₀, ht₀⟩ := hconn.1
  have herase : ∀ t ∈ T, t.erase v ∈ edges T ∧ degree T (t.erase v) = 1 := fun t ht => by
    refine ⟨mem_edges.2 ⟨by rw [Finset.card_erase_of_mem (hv t ht), h3 t ht], t, ht,
      Finset.erase_subset _ _⟩, ?_⟩
    rw [degree, Finset.card_eq_one]
    refine ⟨t, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨ht, Finset.erase_subset _ _⟩, fun s hs => ?_⟩⟩
    obtain ⟨hs, hsub⟩ := Finset.mem_filter.1 hs
    refine (Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [h3 s hs, h3 t ht])).symm
    rcases eq_or_ne i v with hiv | hne
    exacts [hiv ▸ hv s hs, hsub (Finset.mem_erase.2 ⟨hne, hi⟩)]
  refine isDisc_of_eulerChar_eq_one h3 hd hconn
    ⟨_, Finset.mem_filter.2 ⟨(herase t₀ ht₀).1, (herase t₀ ht₀).2⟩⟩ ?_
  have hvV : v ∈ vertices T := mem_vertices.2 ⟨t₀, ht₀, hv t₀ ht₀⟩
  have h1 : ((edges T).filter (v ∈ ·)).card = (vertices T).card - 1 := by
    rw [← Finset.card_erase_of_mem hvV]
    refine (Finset.card_bij (fun w _ => ({v, w} : Finset α)) ?_ ?_ ?_).symm
    · intro w hw
      obtain ⟨hwv, hw⟩ := Finset.mem_erase.1 hw
      obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
      exact Finset.mem_filter.2 ⟨mem_edges.2 ⟨Finset.card_pair hwv.symm, t, ht,
        Finset.insert_subset (hv t ht) (Finset.singleton_subset_iff.2 hwt)⟩, by simp⟩
    · intro a ha b _ hab
      have h : a ∈ ({v, b} : Finset α) := hab ▸ by simp
      simpa [(Finset.mem_erase.1 ha).1] using h
    · intro e he
      obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨hcard, t, ht, het⟩ := mem_edges.1 he
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1
        (show (e.erase v).card = 1 by rw [Finset.card_erase_of_mem hve, hcard])
      obtain ⟨hwv, hwe⟩ := Finset.mem_erase.1 (hw ▸ Finset.mem_singleton_self w : w ∈ e.erase v)
      refine ⟨w, Finset.mem_erase.2 ⟨hwv, mem_vertices.2 ⟨t, ht, het hwe⟩⟩, ?_⟩
      rw [← Finset.insert_erase hve, hw]
  have h2 : ((edges T).filter fun e => ¬ v ∈ e).card = T.card := by
    refine (Finset.card_bij (fun t _ => t.erase v) (fun t ht => Finset.mem_filter.2
      ⟨(herase t ht).1, Finset.notMem_erase _ _⟩) (fun a ha b hb hab => ?_) fun e he => ?_).symm
    · rw [← Finset.insert_erase (hv a ha), hab, Finset.insert_erase (hv b hb)]
    · obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨hcard, t, ht, het⟩ := mem_edges.1 he
      refine ⟨t, ht, (Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_erase.2
        ⟨fun h : i = v => hve (h ▸ hi), het hi⟩) ?_).symm⟩
      rw [Finset.card_erase_of_mem (hv t ht), h3 t ht, hcard]
  have h := Finset.card_filter_add_card_filter_not (s := edges T) fun e => v ∈ e
  have hpos := Finset.card_pos.2 ⟨v, hvV⟩
  rw [eulerChar]
  omega

section Height

variable {n : ℕ}

/-- The largest coordinate other than that at `v`. -/
noncomputable def otherMax (v : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => if i = v then 0 else x i

/-- The height of a point over `v`. -/
noncomputable def cellHeight (v : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  max (1 - x v + otherMax v x) (6 * (1 - x v - otherMax v x))

variable {v i : Fin (n + 1)} {x : Fin (n + 1) → ℝ}

/-- The other coordinates are at most the largest one. -/
theorem le_otherMax (hi : i ≠ v) : x i ≤ otherMax v x :=
  le_of_eq_of_le (by simp [hi]) (Finset.le_sup' (fun i => if i = v then 0 else x i)
    (Finset.mem_univ i))

/-- The largest other coordinate is not negative. -/
theorem otherMax_nonneg : 0 ≤ otherMax v x :=
  le_of_eq_of_le (by simp) (Finset.le_sup' (fun i => if i = v then 0 else x i)
    (Finset.mem_univ v))

/-- A bound on the other coordinates. -/
theorem otherMax_le {b : ℝ} (h0 : 0 ≤ b) (h : ∀ i ≠ v, x i ≤ b) : otherMax v x ≤ b :=
  Finset.sup'_le _ _ fun i _ => by
    split_ifs with hi
    exacts [h0, h i hi]

/-- Points where another coordinate is as large as that at `v` are at height one or more. -/
theorem sub_le_cellHeight (hi : i ≠ v) : x i - x v ≤ cellHeight v x - 1 := by
  have h1 := le_otherMax (x := x) hi
  have h2 : 1 - x v + otherMax v x ≤ cellHeight v x := le_max_left _ _
  linarith

/-- The height is continuous. -/
theorem continuous_cellHeight (v : Fin (n + 1)) : Continuous (cellHeight v) := by
  have : Continuous (otherMax v) := Continuous.finset_sup'_apply _ fun i _ => by
    split_ifs <;> fun_prop
  unfold cellHeight
  fun_prop

/-- The height is linear on rays from `v`. -/
theorem cellHeight_combo {r : ℝ} (hr : 0 ≤ r) :
    cellHeight v (unitVertex v + r • (x - unitVertex v)) = r * cellHeight v x := by
  have hv : (unitVertex v + r • (x - unitVertex v)) v = 1 - r * (1 - x v) := by
    simp [unitVertex_apply]
    ring
  have ho : ∀ i ≠ v, (unitVertex v + r • (x - unitVertex v)) i = r * x i := fun i hi => by
    simp [unitVertex_apply, hi]
  have hA : otherMax v (unitVertex v + r • (x - unitVertex v)) = r * otherMax v x := by
    refine le_antisymm (otherMax_le (mul_nonneg hr otherMax_nonneg) fun i hi =>
      (ho i hi).trans_le (mul_le_mul_of_nonneg_left (le_otherMax hi) hr)) ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i => if i = v then (0 : ℝ) else x i
    rw [show otherMax v x = _ from hj]
    split_ifs with h
    · rw [mul_zero]
      exact otherMax_nonneg
    · exact (ho j h).symm.trans_le (le_otherMax h)
  rw [cellHeight, cellHeight, hv, hA, mul_max_of_nonneg _ _ hr]
  ring_nf

end Height

variable {c : ℕ × List (List ℕ)} {t : Finset (Fin (c.1 + 1))} {v : Fin (c.1 + 1)}
  {x : Fin (c.1 + 1) → ℝ}

/-- A side of a triangle, named by the opposite corner, that no other triangle has. -/
def IsBoundarySide (c : ℕ × List (List ℕ)) (t : Finset (Fin (c.1 + 1))) (a : Fin (c.1 + 1)) :
    Prop :=
  ∀ t', IsTriangle c t' → t.erase a ⊆ t' → t' = t

/-- Below height one the coordinate at `v` is positive. -/
theorem pos_of_cellHeight_le_one (hx : x ∈ (listComplex c).space) (h : cellHeight v x ≤ 1) :
    0 < x v := by
  refine (nonneg_of_mem hx v).lt_of_ne fun h0 => ?_
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, x i ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [(mem_stdSimplex_of_mem hx).2]
    exact one_ne_zero
  have := sub_le_cellHeight (x := x) (i := i) (v := v) fun hiv => hi (hiv ▸ h0.symm)
  have := (nonneg_of_mem hx i).lt_of_ne' hi
  linarith

/-- Below height one a point lies in triangles at `v` only. -/
theorem mem_of_cellHeight_le_one (hx : x ∈ (listComplex c).space) (hsupp : ∀ i ∉ t, x i = 0)
    (h : cellHeight v x ≤ 1) : v ∈ t :=
  by_contra fun hv => (pos_of_cellHeight_le_one hx h).ne' (hsupp v hv)

/-- Where all coordinates are at least `b`, the height is at least `6 b`. -/
theorem mul_le_cellHeight (hx : x ∈ (listComplex c).space) (ht : IsTriangle c t)
    (hsupp : ∀ i ∉ t, x i = 0) (hv : v ∈ t) {b : ℝ} (hb : ∀ i ∈ t, b ≤ x i) :
    6 * b ≤ cellHeight v x := by
  classical
  obtain ⟨a, w, haw, he⟩ := Finset.card_eq_two.1
    (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, ht.1])
  have ha : a ∈ t.erase v := by simp [he]
  have hw : w ∈ t.erase v := by simp [he]
  have hsum := sum_eq_one hx hsupp
  rw [← Finset.add_sum_erase t x hv, he, Finset.sum_pair haw] at hsum
  have hA : otherMax v x ≤ max (x a) (x w) := by
    refine otherMax_le ((nonneg_of_mem hx a).trans (le_max_left _ _)) fun i hi => ?_
    by_cases hit : i ∈ t
    · have hi' : i ∈ t.erase v := Finset.mem_erase.2 ⟨hi, hit⟩
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      exacts [le_max_left _ _, le_max_right _ _]
    · rw [hsupp i hit]
      exact (nonneg_of_mem hx a).trans (le_max_left _ _)
  have hmin : b + max (x a) (x w) ≤ x a + x w := by
    have := hb a (Finset.mem_erase.1 ha).2
    have := hb w (Finset.mem_erase.1 hw).2
    rcases le_total (x a) (x w) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  exact le_trans (by linarith) (le_max_right _ _)

/-- Where the coordinate at `v` is largest and one coordinate is at most a sixth, the height is at
most one. -/
theorem cellHeight_le_one (hx : x ∈ (listComplex c).space) (ht : IsTriangle c t)
    (hsupp : ∀ i ∉ t, x i = 0) (hv : v ∈ t) (hmax : ∀ i ∈ t, x i ≤ x v) {k : Fin (c.1 + 1)}
    (hk : k ∈ t) (hsmall : x k ≤ 1 / 6) : cellHeight v x ≤ 1 := by
  classical
  have hsum := sum_eq_one hx hsupp
  have h0 := nonneg_of_mem hx
  have hvk : k ≠ v := fun h => by
    subst h
    have := Finset.sum_le_card_nsmul t x (x k) hmax
    rw [hsum, ht.1] at this
    simp at this
    linarith
  obtain ⟨a, w, haw, he⟩ := Finset.card_eq_two.1
    (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, ht.1])
  rw [← Finset.add_sum_erase t x hv, he, Finset.sum_pair haw] at hsum
  have hA : otherMax v x ≤ x v := otherMax_le (h0 v) fun i _ => by
    by_cases hit : i ∈ t
    exacts [hmax i hit, (hsupp i hit).trans_le (h0 v)]
  refine max_le (by linarith) ?_
  have hk' : k ∈ t.erase v := Finset.mem_erase.2 ⟨hvk, hk⟩
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hk'
  have hwv : w ≠ v := (Finset.mem_erase.1 (by simp [he] : w ∈ t.erase v)).1
  have hav : a ≠ v := (Finset.mem_erase.1 (by simp [he] : a ∈ t.erase v)).1
  have := le_otherMax (x := x) hwv
  have := le_otherMax (x := x) hav
  rcases hk' with rfl | rfl <;> linarith

/-- The coordinate at `v` is at most one, and one at the vertex only. -/
theorem le_one_of_mem (hx : x ∈ (listComplex c).space) :
    x v ≤ 1 ∧ (¬ x v < 1 → x = unitVertex v) := by
  have hs := mem_stdSimplex_of_mem hx
  have hle1 : x v ≤ 1 := hs.2 ▸ Finset.single_le_sum (fun i _ => hs.1 i) (Finset.mem_univ v)
  refine ⟨hle1, fun h => funext fun i => ?_⟩
  have h1 : x v = 1 := le_antisymm hle1 (not_lt.1 h)
  rcases eq_or_ne i v with rfl | hi
  · simp [unitVertex_apply, h1]
  · have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    rw [hs.2, h1] at this
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hs.1 i).1
      (show ∑ i ∈ Finset.univ.erase v, x i = 0 by linarith) i (by simp [hi])
    simp [unitVertex_apply, hi, h0]

/-- The shrinking of the star of `v` along the rays from `v` onto the cell. -/
noncomputable def starShrink (v : Fin (c.1 + 1)) (y : Fin (c.1 + 1) → ℝ) : Fin (c.1 + 1) → ℝ :=
  if y v < 1 then unitVertex v + ((1 - y v) / cellHeight v y) • (y - unitVertex v) else unitVertex v

/-- The factor of the shrinking. -/
theorem exists_starShrink_eq (hy : x v < 1) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ r * cellHeight v x = 1 - x v ∧
      starShrink v x = unitVertex v + r • (x - unitVertex v) := by
  have hle : 1 - x v ≤ cellHeight v x :=
    le_trans (le_add_of_nonneg_right otherMax_nonneg) (le_max_left _ _)
  have hpos : 0 < cellHeight v x := (sub_pos.2 hy).trans_le hle
  exact ⟨_, div_pos (sub_pos.2 hy) hpos, (div_le_one hpos).2 hle,
    div_mul_cancel₀ _ hpos.ne', if_pos hy⟩

/-- The shrinking carries the coordinate at `v` to the height. -/
theorem cellHeight_starShrink (hx : x ∈ (listComplex c).space) :
    cellHeight v (starShrink v x) = 1 - x v := by
  by_cases h : x v < 1
  · obtain ⟨r, hr, -, hrH, he⟩ := exists_starShrink_eq h
    rw [he, cellHeight_combo hr.le, hrH]
  · have hV : starShrink v x = unitVertex v + (0 : ℝ) • (x - unitVertex v) := by
      simp only [starShrink, if_neg h, zero_smul, add_zero]
    rw [hV, cellHeight_combo le_rfl, zero_mul, le_antisymm (le_one_of_mem hx).1 (not_lt.1 h),
      sub_self]

/-- The shrinking is continuous. -/
theorem continuousOn_starShrink (v : Fin (c.1 + 1)) :
    ContinuousOn (starShrink v) (listComplex c).space := by
  intro y hy
  set V : Fin (c.1 + 1) → ℝ := unitVertex v
  by_cases h : y v < 1
  · have hev : ∀ᶠ z in nhdsWithin y (listComplex c).space, z v < 1 :=
      eventually_nhdsWithin_of_eventually_nhds
        ((continuous_apply v).continuousAt.eventually_lt continuousAt_const h)
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun z =>
      V + ((1 - z v) / cellHeight v z) • (z - V)) ?_ (hev.mono fun z hz => if_pos hz) (if_pos h)
    obtain ⟨r, -, -, hrH, -⟩ := exists_starShrink_eq h
    have hpos : cellHeight v y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hrH; linarith
    exact (continuousAt_const.add (((continuousAt_const.sub (continuous_apply v).continuousAt).div
      (continuous_cellHeight v).continuousAt hpos).smul
      (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  · obtain rfl := (le_one_of_mem hy).2 h
    have hV : starShrink v V = V := if_neg h
    rw [ContinuousWithinAt, hV, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun z => ‖z - V‖) (Filter.Eventually.of_forall fun z =>
      norm_nonneg _) (Filter.Eventually.of_forall fun z => ?_) ?_
    · by_cases hz : z v < 1
      · obtain ⟨r, hr, hr1, -, he⟩ := exists_starShrink_eq hz
        rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hr1
      · simp [starShrink, if_neg hz, V]
    · exact (tendsto_iff_norm_sub_tendsto_zero.1 Filter.tendsto_id).mono_left nhdsWithin_le_nhds

/-- The shrinking keeps each triangle at `v`. -/
theorem starShrink_mem (ht : IsTriangle c t) (hvt : v ∈ t) (hx : x ∈ (listComplex c).space)
    (hsupp : ∀ i ∉ t, x i = 0) : starShrink v x ∈ (listComplex c).space := by
  refine (listComplex c).convexHull_subset_space ht.mem_faces ?_
  have hVs : unitVertex v ∈ convexHull ℝ ((t.map unitVertex) : Set (Fin (c.1 + 1) → ℝ)) :=
    subset_convexHull ℝ _ ((Finset.mem_map' _).2 hvt)
  by_cases h : x v < 1
  · obtain ⟨r, hr, hr1, -, he⟩ := exists_starShrink_eq h
    rw [he]
    exact (convex_convexHull ℝ _).add_smul_sub_mem hVs
      ((convexHull_map_unitVertex t).symm.subset ⟨mem_stdSimplex_of_mem hx, hsupp⟩)
      ⟨hr.le, hr1⟩
  · simpa only [starShrink, if_neg h] using hVs

/-- The shrinking keeps the sides at `v`. -/
theorem starShrink_eq_zero_iff (hx : x ∈ (listComplex c).space) {i : Fin (c.1 + 1)} (hi : i ≠ v) :
    starShrink v x i = 0 ↔ x i = 0 := by
  by_cases h : x v < 1
  · obtain ⟨r, hr, -, -, he⟩ := exists_starShrink_eq h
    rw [he, show (unitVertex v + r • (x - unitVertex v)) i = r * x i by
      simp [unitVertex_apply, hi], mul_eq_zero, or_iff_right hr.ne']
  · simp [starShrink, (le_one_of_mem hx).2 h]

/-- The shrinking is injective. -/
theorem injOn_starShrink (v : Fin (c.1 + 1)) :
    InjOn (starShrink v) (listComplex c).space := by
  intro y hy w hw h
  have hyy : y v = w v := by
    have := (cellHeight_starShrink (v := v) hy).symm.trans
      ((congrArg (cellHeight v) h).trans (cellHeight_starShrink hw))
    linarith
  by_cases hlt : y v < 1
  · obtain ⟨r, hr, -, -, he⟩ := exists_starShrink_eq hlt
    obtain ⟨r', hr', -, -, he'⟩ := exists_starShrink_eq (x := w) (hyy ▸ hlt)
    rw [he, he', add_right_inj] at h
    obtain rfl : r = r' := by
      have hl := congrFun h v
      simp [unitVertex_apply, ← hyy] at hl
      exact hl.resolve_right (by linarith)
    exact sub_left_inj.1 (smul_right_injective _ hr.ne' h)
  · rw [(le_one_of_mem hy).2 hlt, (le_one_of_mem hw).2 (hyy ▸ hlt)]

/-- Every point of height at most one is the shrinking of a point of the star. -/
theorem exists_starShrink_preimage (hx : x ∈ (listComplex c).space) (ht : IsTriangle c t)
    (hxt : ∀ i ∉ t, x i = 0) (hvt : v ∈ t) (hle : cellHeight v x ≤ 1) :
    ∃ y ∈ (listComplex c).space, (∀ i ∉ t, y i = 0) ∧ starShrink v y = x := by
  classical
  set V : Fin (c.1 + 1) → ℝ := unitVertex v
  by_cases hlt : x v < 1
  · obtain ⟨-, -, -, hcH, -⟩ := exists_starShrink_eq hlt
    have hpos : 0 < cellHeight v x := (sub_pos.2 hlt).trans_le
      (le_trans (le_add_of_nonneg_right otherMax_nonneg) (le_max_left _ _))
    set r := cellHeight v x / (1 - x v)
    have hr : 0 < r := div_pos hpos (sub_pos.2 hlt)
    have hrm : r * (1 - x v) = cellHeight v x := div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
    set y := V + r • (x - V)
    have hyv : 1 - y v = cellHeight v x := by
      rw [← hrm]
      simp [y, V, unitVertex_apply]
      ring
    have hco : ∀ i ≠ v, y i = r * x i := fun i hi => by simp [y, V, unitVertex_apply, hi]
    have hy0 : ∀ i ∉ t, y i = 0 := fun i hi => by
      rw [hco i fun h => hi (h ▸ hvt), hxt i hi, mul_zero]
    refine ⟨y, (ht.mem_space (fun i _ => ?_) hy0 ?_).2, hy0, ?_⟩
    · rcases eq_or_ne i v with rfl | hne
      · linarith
      · exact (mul_nonneg hr.le (nonneg_of_mem hx i)).trans_eq (hco i hne).symm
    · simp only [y, V, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, unitVertex_apply,
        Finset.sum_ite_eq', hvt, if_true, sum_eq_one hx hxt]
      ring
    · obtain ⟨r', -, -, hrH', he'⟩ := exists_starShrink_eq (x := y) (v := v) (by linarith)
      rw [cellHeight_combo hr.le, hyv, ← mul_assoc] at hrH'
      rw [he', add_sub_cancel_left, smul_smul,
        mul_right_cancel₀ hpos.ne' (hrH'.trans (one_mul _).symm), one_smul, add_sub_cancel]
  · obtain rfl := (le_one_of_mem hx).2 hlt
    exact ⟨_, hx, hxt, if_neg (by simp [unitVertex_apply])⟩

/-- A piecewise affine square is a closed disc, sphere to rim. -/
theorem exists_disc_of_bijOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : (Fin 2 → ℝ) → E} {D : Set E} (hj : IsPiecewiseAffineBijOn j (plBall 2) D) :
    ∃ δ : C((closedBall (0 : ℂ) 1), E), Function.Injective δ ∧ range δ = D ∧
      ∀ z, δ z ∈ j '' plSphere 1 ↔ ‖(z : ℂ)‖ = 1 := by
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)
  have hint : L ⁻¹' ball 0 1 = interior (L ⁻¹' plBall 2) := by
    rw [← interior_closedBall (0 : Fin 2 → ℝ) one_ne_zero, ← plBall_eq_closedBall]
    exact L.toHomeomorph.preimage_interior _
  obtain ⟨e, hei, her, heo⟩ := exists_closedBall_map (s := L ⁻¹' plBall 2)
    ((convex_plBall 2).linear_preimage (L : ℂ →ₗ[ℝ] (Fin 2 → ℝ)))
    (hint ▸ ⟨0, by simp⟩ : (interior (L ⁻¹' plBall 2)).Nonempty)
    ((L.toHomeomorph.isCompact_preimage.2 (isCompact_plBall 2)).isBounded)
  have hLe : range (L ∘ e) = plBall 2 := by
    rw [range_comp, her, ((isCompact_plBall 2).isClosed.preimage L.continuous).closure_eq,
      image_preimage_eq _ L.surjective]
  have hmem : ∀ z, L (e z) ∈ plBall 2 := fun z => hLe.subset (mem_range_self (f := L ∘ e) z)
  refine ⟨⟨fun z => j (L (e z)), hj.isPiecewiseAffineOn.1.comp_continuous (by fun_prop) hmem⟩,
    fun z w h => hei (L.injective (hj.bijOn.injOn (hmem z) (hmem w) h)), ?_, fun z => ?_⟩
  · show range (j ∘ L ∘ e) = D
    rw [range_comp, hLe, hj.bijOn.image_eq]
  · show j (L (e z)) ∈ _ ↔ _
    rw [hj.bijOn.injOn.mem_image_iff (plSphere_subset_plBall 1) (hmem z)]
    have hopen : L (e z) ∈ ball (0 : Fin 2 → ℝ) 1 ↔ ‖(z : ℂ)‖ < 1 := by
      rw [← mem_preimage, hint, ← heo, hei.mem_set_image]
      rfl
    have hz := (plBall_eq_closedBall 2).subset (hmem z)
    rw [plSphere_eq_sphere, mem_sphere, ← not_iff_not]
    constructor
    · exact fun h => (hopen.1 (mem_ball.2 ((mem_closedBall.1 hz).lt_of_ne h))).ne
    · exact fun h => (mem_ball.1 (hopen.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne h))).ne

variable (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
include hM

/-- The closed star of a vertex of a listed surface is a closed disc; its rim is where the
coordinate at the vertex vanishes, and the boundary sides at the vertex. -/
theorem exists_star_disc (hv : ∃ t, IsTriangle c t ∧ v ∈ t) :
    ∃ δ : C((closedBall (0 : ℂ) 1), Fin (c.1 + 1) → ℝ), Function.Injective δ ∧
      (∀ y, y ∈ range δ ↔ y ∈ (listComplex c).space ∧
        ∃ t, IsTriangle c t ∧ v ∈ t ∧ ∀ i ∉ t, y i = 0) ∧
      ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 ↔ δ z v = 0 ∨ ∃ t a,
        IsTriangle c t ∧ v ∈ t ∧ a ∈ t ∧ a ≠ v ∧ IsBoundarySide c t a ∧
          ∀ i ∉ t.erase a, δ z i = 0 := by
  classical
  set K := listComplex c
  have hK := finite_faces_listComplex c
  set T := (topFaces hK 2).filter (unitVertex v ∈ ·)
  have hmem : ∀ s, s ∈ T ↔ ∃ t, IsTriangle c t ∧ v ∈ t ∧ t.map unitVertex = s := by
    intro s
    simp only [T, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hV⟩
      obtain ⟨t, ht, rfl⟩ := exists_isTriangle_of_mem_topFaces hs
      exact ⟨t, ht, (Finset.mem_map' unitVertex).1 hV, rfl⟩
    · rintro ⟨t, ht, hvt, rfl⟩
      exact ⟨ht.mem_topFaces, (Finset.mem_map' unitVertex).2 hvt⟩
  have h3 : ∀ s ∈ T, s ∈ K.faces ∧ s.card = 3 := fun s hs =>
    (Canon.mem_topFaces _).1 (Finset.mem_filter.1 hs).1
  have hdisc : TriangleSurface.IsDisc T := by
    refine isDisc_of_forall_mem (fun s hs => (h3 s hs).2) (fun s hs => (Finset.mem_filter.1 hs).2)
      (fun e he => degree_le_two hK hM (Finset.filter_subset _ _) he) ⟨?_, fun s hs u hu => ?_⟩
    · obtain ⟨t, ht, hvt⟩ := hv
      exact ⟨_, (hmem _).2 ⟨t, ht, hvt, rfl⟩⟩
    · obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
      obtain ⟨hu, hvu⟩ := Finset.mem_filter.1 hu
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _
        (reflTransGen_adj_star hK hM hs hvs hu hvu)
      exact ⟨hab.1, hab.2.1, hab.2.2.imp fun e h => ⟨h.1, trivial, h.2.2⟩⟩
  obtain ⟨j, hj, hjr⟩ := hdisc.exists_bijOn_plBall (g := id)
    (fun s hs => K.indep (h3 s hs).1) fun s hs u hu => by
      simpa [Finset.coe_inter] using K.inter_subset_convexHull (h3 s hs).1 (h3 u hu).1
  simp only [id, image_id'] at hj hjr
  obtain ⟨δ, hδ, hδr, hδs⟩ := exists_disc_of_bijOn hj
  have hstar : ∀ y, y ∈ range δ ↔ y ∈ K.space ∧
      ∃ t, IsTriangle c t ∧ v ∈ t ∧ ∀ i ∉ t, y i = 0 := by
    intro y
    rw [hδr, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hys⟩
      obtain ⟨t, ht, hvt, rfl⟩ := (hmem s).1 hs
      exact ⟨K.convexHull_subset_space (h3 _ hs).1 hys, t, ht, hvt, eq_zero_of_mem_convexHull hys⟩
    · rintro ⟨hy, t, ht, hvt, hz⟩
      exact ⟨_, (hmem _).2 ⟨t, ht, hvt, rfl⟩,
        (convexHull_map_unitVertex t).symm.subset ⟨mem_stdSimplex_of_mem hy, hz⟩⟩
  refine ⟨δ, hδ, hstar, fun z => ?_⟩
  obtain ⟨hyK, t₁, ht₁, hvt₁, hy₁⟩ := (hstar (δ z)).1 (mem_range_self (f := δ) z)
  rw [← hδs, hjr, mem_iUnion₂]
  constructor
  · rintro ⟨f, hf, hyf⟩
    obtain ⟨hfe, hdeg⟩ := Finset.mem_filter.1 hf
    obtain ⟨hfc, s, hs, hfs⟩ := mem_edges.1 hfe
    obtain ⟨t, ht, hvt, rfl⟩ := (hmem s).1 hs
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hfs
    rw [Finset.card_map] at hfc
    have hz := eq_zero_of_mem_convexHull hyf
    by_cases hvu : v ∈ u
    · obtain ⟨a, hat, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show u.card < t.card by rw [ht.1]; omega)
      have hue : t.erase a = u := by
        refine (Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_erase.2
          ⟨fun h : i = a => hau (h ▸ hi), hu hi⟩) ?_).symm
        rw [Finset.card_erase_of_mem hat, ht.1, hfc]
      refine Or.inr ⟨t, a, ht, hvt, hat, fun h => hau (h ▸ hvu), fun t' ht' hsub => ?_,
        fun i hi => hz i (hue ▸ hi)⟩
      rw [hue] at hsub
      exact Finset.map_injective _ (Finset.card_le_one.1 hdeg.le _ (Finset.mem_filter.2
        ⟨(hmem _).2 ⟨t', ht', hsub hvu, rfl⟩, Finset.map_subset_map.2 hsub⟩) _
        (Finset.mem_filter.2 ⟨hs, hfs⟩))
    · exact Or.inl (hz v hvu)
  · intro hy
    have key : ∀ t a, IsTriangle c t → v ∈ t → a ∈ t →
        (∀ t', IsTriangle c t' → v ∈ t' → t.erase a ⊆ t' → t' = t) →
        (∀ i ∉ t.erase a, δ z i = 0) →
        ∃ f, ∃ (_ : f ∈ boundary T), δ z ∈ convexHull ℝ (f : Set (Fin (c.1 + 1) → ℝ)) := by
      intro t a ht hvt hat hu hz
      have hts : t.map unitVertex ∈ T ∧ (t.erase a).map unitVertex ⊆ t.map unitVertex :=
        ⟨(hmem _).2 ⟨t, ht, hvt, rfl⟩, Finset.map_subset_map.2 (Finset.erase_subset _ _)⟩
      refine ⟨(t.erase a).map unitVertex, Finset.mem_filter.2 ⟨mem_edges.2
        ⟨by rw [Finset.card_map, Finset.card_erase_of_mem hat, ht.1], _, hts⟩,
        Finset.card_eq_one.2 ⟨t.map unitVertex, Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_filter.2 hts, fun s hs => ?_⟩⟩⟩,
        (convexHull_map_unitVertex _).symm.subset ⟨mem_stdSimplex_of_mem hyK, hz⟩⟩
      obtain ⟨hs, hsub⟩ := Finset.mem_filter.1 hs
      obtain ⟨t', ht', hvt', rfl⟩ := (hmem s).1 hs
      rw [hu t' ht' hvt' (Finset.map_subset_map.1 hsub)]
    rcases hy with h0 | ⟨t, a, ht, hvt, hat, -, hb, hz⟩
    · refine key t₁ v ht₁ hvt₁ hvt₁ (fun t' ht' hvt' hsub => ?_) fun i hi => ?_
      · refine (Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [ht₁.1, ht'.1])).symm
        rcases eq_or_ne i v with rfl | hne
        exacts [hvt', hsub (Finset.mem_erase.2 ⟨hne, hi⟩)]
      · rcases eq_or_ne i v with rfl | hne
        exacts [h0, hy₁ i fun h => hi (Finset.mem_erase.2 ⟨hne, h⟩)]
    · exact key t a ht hvt hat (fun t' ht' _ => hb t' ht') hz

/-- The cell around a vertex of a listed surface is a closed disc; its rim is at height one or on
a boundary side, and the open disc is below height one and off the boundary sides. -/
theorem exists_star_cell (hv : ∃ t, IsTriangle c t ∧ v ∈ t) :
    ∃ δ : C((closedBall (0 : ℂ) 1), (listComplex c).space), Function.Injective δ ∧
      (∀ x : (listComplex c).space, x ∈ range δ ↔ cellHeight v (x : _ → ℝ) ≤ 1) ∧
      (∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → cellHeight v (δ z : _ → ℝ) < 1 ∧
        ∀ t a, IsTriangle c t → v ∈ t → a ∈ t → a ≠ v → IsBoundarySide c t a →
          ¬ ∀ i ∉ t.erase a, (δ z : _ → ℝ) i = 0) ∧
      ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → cellHeight v (δ z : _ → ℝ) = 1 ∨
        ∃ t a, IsTriangle c t ∧ v ∈ t ∧ a ∈ t ∧ a ≠ v ∧ IsBoundarySide c t a ∧
          ∀ i ∉ t.erase a, (δ z : _ → ℝ) i = 0 := by
  classical
  obtain ⟨η, hη, hηr, hηs⟩ := exists_star_disc hM hv
  have hyK : ∀ z, η z ∈ (listComplex c).space := fun z => ((hηr _).1 (mem_range_self z)).1
  have hψmem : ∀ z, starShrink v (η z) ∈ (listComplex c).space := fun z => by
    obtain ⟨-, t, ht, hvt, hy⟩ := (hηr _).1 (mem_range_self z)
    exact starShrink_mem ht hvt (hyK z) hy
  let δ : C((closedBall (0 : ℂ) 1), (listComplex c).space) :=
    ⟨fun z => ⟨starShrink v (η z), hψmem z⟩,
      ((continuousOn_starShrink v).comp_continuous η.continuous hyK).subtype_mk _⟩
  have hzH : ∀ z, cellHeight v (δ z : _ → ℝ) = 1 - η z v := fun z => cellHeight_starShrink (hyK z)
  have hside : ∀ z (t : Finset (Fin (c.1 + 1))) a, v ∈ t → a ≠ v →
      ((∀ i ∉ t.erase a, (δ z : _ → ℝ) i = 0) ↔ ∀ i ∉ t.erase a, η z i = 0) :=
    fun z t a hvt hav => forall₂_congr fun i hi => starShrink_eq_zero_iff (hyK z)
      fun h => hi (h ▸ Finset.mem_erase.2 ⟨hav.symm, hvt⟩)
  refine ⟨δ, fun z w h => hη (injOn_starShrink v (hyK z) (hyK w) (congrArg Subtype.val h)),
    fun x => ⟨?_, fun hx => ?_⟩, fun z hz => ⟨?_, ?_⟩, fun z hz => ?_⟩
  · rintro ⟨z, rfl⟩
    rw [hzH]
    linarith [nonneg_of_mem (hyK z) v]
  · obtain ⟨t, ht, hxt⟩ := exists_isTriangle hM x.2
    have hvt : v ∈ t := mem_of_cellHeight_le_one x.2 hxt hx
    obtain ⟨y, hy, hy0, he⟩ := exists_starShrink_preimage x.2 ht hxt hvt hx
    obtain ⟨z, rfl⟩ := (hηr y).2 ⟨hy, t, ht, hvt, hy0⟩
    exact ⟨z, Subtype.ext he⟩
  · have hn : η z v ≠ 0 := fun h => hz.ne ((hηs z).2 (Or.inl h))
    rw [hzH]
    linarith [(nonneg_of_mem (hyK z) v).lt_of_ne' hn]
  · intro t a ht hvt hat hav hb hall
    exact hz.ne ((hηs z).2 (Or.inr ⟨t, a, ht, hvt, hat, hav, hb, (hside z t a hvt hav).1 hall⟩))
  · rcases (hηs z).1 hz with h | ⟨t, a, ht, hvt, hat, hav, hb, hall⟩
    · exact Or.inl (by rw [hzH, h, sub_zero])
    · exact Or.inr ⟨t, a, ht, hvt, hat, hav, hb, (hside z t a hvt hav).2 hall⟩

variable (c) in
omit hM in
/-- The points of the boundary sides. -/
def boundarySides : Set (Fin (c.1 + 1) → ℝ) :=
  {x | ∃ t a, IsTriangle c t ∧ a ∈ t ∧ IsBoundarySide c t a ∧ ∀ i ∉ t.erase a, x i = 0}

/-- The points off the boundary sides are those in open discs. -/
theorem notMem_boundarySides_iff {x : (listComplex c).space} :
    (x : Fin (c.1 + 1) → ℝ) ∉ boundarySides c ↔
      ∃ δ : C((closedBall (0 : ℂ) 1), (listComplex c).space), Function.Injective δ ∧
        ∃ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 ∧ δ z = x := by
  have key : ∀ v, (x : Fin (c.1 + 1) → ℝ) v ≠ 0 →
      ∃ δ : C((closedBall (0 : ℂ) 1), (listComplex c).space), Function.Injective δ ∧
        (∀ y : (listComplex c).space, (y : Fin (c.1 + 1) → ℝ) v ≠ 0 → y ∈ range δ) ∧
        ∀ z, δ z = x → (‖(z : ℂ)‖ = 1 ↔ (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c) := by
    intro v hv
    have hstar : ∀ y : (listComplex c).space, (y : Fin (c.1 + 1) → ℝ) v ≠ 0 →
        ∃ t, IsTriangle c t ∧ v ∈ t ∧ ∀ i ∉ t, (y : Fin (c.1 + 1) → ℝ) i = 0 := fun y hy => by
      obtain ⟨t, ht, h⟩ := exists_isTriangle hM y.2
      exact ⟨t, ht, by_contra fun hn => hy (h v hn), h⟩
    obtain ⟨t, ht, hvt, hx⟩ := hstar x hv
    obtain ⟨η, hη, hηr, hηs⟩ := exists_star_disc hM ⟨t, ht, hvt⟩
    refine ⟨⟨fun u => ⟨η u, ((hηr _).1 (mem_range_self u)).1⟩, by fun_prop⟩,
      fun u u' h => hη (congrArg Subtype.val h), fun y hy => ?_, fun z hz => (hηs z).trans ?_⟩
    · obtain ⟨u, hu⟩ := (hηr y).2 ⟨y.2, hstar y hy⟩
      exact ⟨u, Subtype.ext hu⟩
    · have hz : η z = x := congrArg Subtype.val hz
      rw [hz]
      constructor
      · rintro (h | ⟨t, a, ht, -, ha, -, h⟩)
        exacts [absurd h hv, ⟨t, a, ht, ha, h⟩]
      · rintro ⟨t, a, ht, ha, hb, h⟩
        obtain ⟨hva, hvt⟩ := Finset.mem_erase.1 (by_contra fun hn => hv (h v hn) : v ∈ t.erase a)
        exact Or.inr ⟨t, a, ht, hvt, ha, hva.symm, hb, h⟩
  obtain ⟨v, hv⟩ : ∃ v, (x : Fin (c.1 + 1) → ℝ) v ≠ 0 := by
    by_contra! h0
    simpa [h0] using (mem_stdSimplex_of_mem x.2).2
  obtain ⟨η, hη, hηr, hηs⟩ := key v hv
  obtain ⟨w, hw⟩ := hηr x hv
  constructor
  · exact fun h => ⟨η, hη, w, (mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h' =>
      h ((hηs w hw).1 h'), hw⟩
  rintro ⟨δ, hδ, z, hz, rfl⟩ h
  -- the disc as a map of the open round disc
  let π : ℂ → Fin (c.1 + 1) → ℝ := Function.extend Subtype.val (fun u => (δ u : _ → ℝ)) 0
  have hπ : ∀ u : (closedBall (0 : ℂ) 1), π u = δ u := fun u =>
    Subtype.val_injective.extend_apply _ _ u
  have hπc : ContinuousOn π (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp δ.continuous).congr fun u => (hπ u).symm
  refine notMem_rim_of_plane hη (W := ball 0 1 ∩ π ⁻¹' {x | x v ≠ 0})
    (hπc.isOpen_inter_preimage isOpen_ball
      (isOpen_ne_fun (continuous_apply v) continuous_const))
    (hπc.mono inter_subset_left) (fun u hu u' hu' h => ?_) (fun u hu => ?_)
    ⟨mem_ball_zero_iff.2 hz, by simpa [hπ] using hv⟩
    ⟨w, (hηs w hw).2 h, (congrArg Subtype.val hw).trans (hπ z).symm⟩
  · rw [hπ ⟨u, ball_subset_closedBall hu.1⟩, hπ ⟨u', ball_subset_closedBall hu'.1⟩] at h
    exact congrArg Subtype.val (hδ (Subtype.ext h))
  · obtain ⟨hu, hv⟩ := hu
    rw [mem_preimage, hπ ⟨u, ball_subset_closedBall hu⟩] at hv
    obtain ⟨u', hu'⟩ := hηr _ hv
    exact ⟨u', (congrArg Subtype.val hu').trans (hπ ⟨u, ball_subset_closedBall hu⟩).symm⟩

/-- Homeomorphisms keep the boundary sides. -/
theorem apply_mem_boundarySides_iff (h : (listComplex c).space ≃ₜ (listComplex c).space)
    {x : (listComplex c).space} :
    (h x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c ↔ (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c := by
  rw [← not_iff_not, notMem_boundarySides_iff hM, notMem_boundarySides_iff hM]
  constructor
  · rintro ⟨δ, hδ, z, hz, he⟩
    exact ⟨⟨h.symm ∘ δ, by fun_prop⟩, h.symm.injective.comp hδ, z, hz, h.symm_apply_eq.2 he⟩
  · rintro ⟨δ, hδ, z, hz, rfl⟩
    exact ⟨⟨h ∘ δ, by fun_prop⟩, h.injective.comp hδ, z, hz, rfl⟩

end NormalSurfaces.Conjugacy
