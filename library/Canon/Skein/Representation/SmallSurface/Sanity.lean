import Canon.Skein.Representation.SmallSurface
import Canon.Lemmas.Skein.UnitSquareTorus

/-!
# Tests: the square model of the once-punctured torus and its curves `X₁`, `X₂`, `X₃`, `P`

The torus is `UnitAddCircle × UnitAddCircle`, and `squareTorusMk x y` is the image of the point
`(x, y)` of the plane, so of the unit square.  The tests check that

* `squareTorusMk` identifies exactly the pairs of opposite sides of the unit square, in the
  standard way, and presents the torus as the quotient space of the square;
* `PuncturedSquareTorus` is the image of the square without its four corners: the torus without
  one point, a connected, non-compact open subset of the torus;
* `curveX1`, `curveX2`, `curveX3` are the vertical circle `x = 1/2`, the horizontal circle
  `y = 1/2` and the circle of slope `1` through `(1/2, 0)` and `(0, 1/2)`: each is an embedded
  circle, any two of them meet in exactly one point, and the three have no common point;
* `punctureLoop` is an embedded circle that separates a punctured neighbourhood of the missing
  point from the three curves.
-/

namespace Skein.SmallSurfaceSanity

open Set Topology PuncturedSquareTorus

/-! ### The square with its opposite sides identified -/

/-- Two points of the plane have the same image in the torus exactly when they differ by a vector
with integer coordinates. -/
theorem squareTorusMk_eq_iff {x y x' y' : ℝ} :
    squareTorusMk x y = squareTorusMk x' y' ↔ (∃ m : ℤ, x - x' = m) ∧ ∃ n : ℤ, y - y' = n := by
  simp only [squareTorusMk, Prod.mk.injEq, UnitAddCircle.coe_eq_coe_iff_exists_int]

/-- The left and the right side of the square are identified, at equal heights. -/
theorem squareTorusMk_left_eq_right (y : ℝ) : squareTorusMk 0 y = squareTorusMk 1 y :=
  squareTorusMk_eq_iff.2 ⟨⟨-1, by norm_num⟩, ⟨0, by norm_num⟩⟩

/-- The bottom and the top side of the square are identified, at equal abscissas. -/
theorem squareTorusMk_bottom_eq_top (x : ℝ) : squareTorusMk x 0 = squareTorusMk x 1 :=
  squareTorusMk_eq_iff.2 ⟨⟨0, by norm_num⟩, ⟨-1, by norm_num⟩⟩

/-- On the closed unit square the identifications are the standard ones and no others: two points
have the same image exactly when their abscissas are equal or are `0` and `1`, and their ordinates
are equal or are `0` and `1`.  So each side is glued to the opposite side by a translation, the
four corners become one point, and no two points inside the square are identified. -/
theorem squareTorusMk_eq_iff_of_mem_Icc {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    squareTorusMk x y = squareTorusMk x' y' ↔
      (x = x' ∨ (x = 0 ∧ x' = 1) ∨ (x = 1 ∧ x' = 0)) ∧
        (y = y' ∨ (y = 0 ∧ y' = 1) ∨ (y = 1 ∧ y' = 0)) := by
  have key : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ((∃ m : ℤ, a - b = m) ↔ (a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) := by
    intro a b ha hb
    constructor
    · rintro ⟨m, hm⟩
      have h1 : (-2 : ℝ) < m := by rw [← hm]; linarith [ha.1, hb.2]
      have h2 : (m : ℝ) < 2 := by rw [← hm]; linarith [ha.2, hb.1]
      have h1' : -2 < m := by exact_mod_cast h1
      have h2' : m < 2 := by exact_mod_cast h2
      have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl | rfl
      · right; left
        constructor <;> push_cast at hm <;> linarith [ha.1, hb.2]
      · left; push_cast at hm; linarith
      · right; right
        constructor <;> push_cast at hm <;> linarith [ha.2, hb.1]
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
  rw [squareTorusMk_eq_iff, key hx hx', key hy hy']

/-- The four corners of the square have the same image. -/
theorem squareTorusMk_corners :
    squareTorusMk 1 0 = squareTorusMk 0 0 ∧ squareTorusMk 0 1 = squareTorusMk 0 0 ∧
      squareTorusMk 1 1 = squareTorusMk 0 0 :=
  ⟨squareTorusMk_eq_iff.2 ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩,
    squareTorusMk_eq_iff.2 ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩,
    squareTorusMk_eq_iff.2 ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩⟩

/-- No identification is made in the half-open square `[0, 1) × [0, 1)`. -/
theorem squareTorusMk_injOn :
    InjOn (fun p : ℝ × ℝ => squareTorusMk p.1 p.2) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
  simp only [squareTorusMk, Prod.mk.injEq] at h
  have h1 : |x - x'| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have h2 : |y - y'| < 1 := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  rw [UnitAddCircle.coe_eq_coe_iff_of_abs_sub_lt_one h1,
    UnitAddCircle.coe_eq_coe_iff_of_abs_sub_lt_one h2] at h
  exact Prod.ext h.1 h.2

/-- Two points on the middle horizontal line of the square, at a quarter and at three quarters,
are not identified. -/
theorem squareTorusMk_quarter_ne :
    squareTorusMk (1 / 4) (1 / 2) ≠ squareTorusMk (3 / 4) (1 / 2) := by
  intro h
  rw [squareTorusMk_eq_iff_of_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩] at h
  norm_num at h

/-- The sides are glued by translations, not by a reflection as for a Klein bottle: the point at
height `1/4` on the left side is not identified with the point at height `3/4` on the right
side. -/
theorem squareTorusMk_left_ne_right_flipped :
    squareTorusMk 0 (1 / 4) ≠ squareTorusMk 1 (3 / 4) := by
  intro h
  rw [squareTorusMk_eq_iff_of_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩] at h
  norm_num at h

/-- The map from the plane to the torus is continuous. -/
theorem continuous_squareTorusMk : Continuous fun p : ℝ × ℝ => squareTorusMk p.1 p.2 :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

/-- Every point of the torus is the image of a point of the half-open square `[0, 1) × [0, 1)`. -/
theorem exists_squareTorusMk_eq (q : UnitAddCircle × UnitAddCircle) :
    ∃ x ∈ Ico (0 : ℝ) 1, ∃ y ∈ Ico (0 : ℝ) 1, squareTorusMk x y = q := by
  obtain ⟨a, b⟩ := q
  have h1 : a ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  have h2 : b ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, rfl⟩ := h2
  rw [zero_add] at hx hy
  exact ⟨x, hx, y, hy, rfl⟩

/-- The torus is the quotient space of the closed unit square by the identifications made by
`squareTorusMk`: the map from the square to the torus is a topological quotient map. -/
theorem isQuotientMap_squareTorusMk :
    IsQuotientMap fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => squareTorusMk p.1 p.2 := by
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => squareTorusMk p.1 p.2 :=
    continuous_squareTorusMk.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine IsClosedMap.isQuotientMap hc.isClosedMap hc fun q => ?_
  obtain ⟨x, hx, y, hy, h⟩ := exists_squareTorusMk_eq q
  exact ⟨(⟨x, Ico_subset_Icc_self hx⟩, ⟨y, Ico_subset_Icc_self hy⟩), h⟩

/-! ### The torus without a point -/

/-- A point of the closed square is sent to the removed point exactly when it is a corner. -/
theorem squareTorusMk_eq_corner_iff {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    squareTorusMk x y = squareTorusMk 0 0 ↔ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  rw [squareTorusMk_eq_iff_of_mem_Icc hx hy ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rcases h1 with h | h | h
      exacts [Or.inl h, Or.inl h.1, Or.inr h.1]
    · rcases h2 with h | h | h
      exacts [Or.inl h, Or.inl h.1, Or.inr h.1]
  · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num

/-- The points of `PuncturedSquareTorus` are the images of the points of the closed unit square
other than its four corners. -/
theorem range_val_eq_image :
    range (Subtype.val : PuncturedSquareTorus → UnitAddCircle × UnitAddCircle) =
      (fun p : ℝ × ℝ => squareTorusMk p.1 p.2) '' {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        ¬((p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))} := by
  rw [Subtype.range_coe_subtype]
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_squareTorusMk_eq q
    refine ⟨(x, y), ⟨Ico_subset_Icc_self hx, Ico_subset_Icc_self hy, fun hc => hq ?_⟩, rfl⟩
    exact (squareTorusMk_eq_corner_iff (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy)).2 hc
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hc⟩, rfl⟩ h
    exact hc ((squareTorusMk_eq_corner_iff hx hy).1 h)

/-- Exactly one point of the torus is missing: the common image of the four corners. -/
theorem compl_range_val :
    (range (Subtype.val : PuncturedSquareTorus → UnitAddCircle × UnitAddCircle))ᶜ =
      {squareTorusMk 0 0} := by
  rw [Subtype.range_coe_subtype]
  ext q
  simp

/-- No corner of the square gives a point of the punctured torus. -/
theorem not_exists_val_eq_corner : ¬∃ p : PuncturedSquareTorus, p.1 = squareTorusMk 1 1 := by
  rintro ⟨p, hp⟩
  exact p.2 (hp.trans squareTorusMk_corners.2.2)

/-- The centre of the square gives a point of the punctured torus. -/
theorem exists_val_eq_centre : ∃ p : PuncturedSquareTorus, p.1 = squareTorusMk (1 / 2) (1 / 2) := by
  refine ⟨⟨squareTorusMk (1 / 2) (1 / 2), fun h => ?_⟩, rfl⟩
  rw [squareTorusMk_eq_corner_iff ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩] at h
  norm_num at h

/-- The punctured torus is an open subset of the torus. -/
theorem isOpen_range_val :
    IsOpen (range (Subtype.val : PuncturedSquareTorus → UnitAddCircle × UnitAddCircle)) := by
  rw [Subtype.range_coe_subtype]
  exact isOpen_ne

/-- The punctured torus is not compact, unlike the torus. -/
theorem not_compactSpace : ¬CompactSpace PuncturedSquareTorus := by
  intro hK
  have hcl :
      IsClosed (range (Subtype.val : PuncturedSquareTorus → UnitAddCircle × UnitAddCircle)) :=
    (isCompact_range continuous_subtype_val).isClosed
  rw [← isOpen_compl_iff, compl_range_val] at hcl
  have hop : IsOpen ((fun t : ℝ => squareTorusMk t 0) ⁻¹' {squareTorusMk 0 0}) :=
    hcl.preimage (continuous_squareTorusMk.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop 0 rfl
  have hmem : min (ε / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h := hball hmem
  rw [mem_preimage, mem_singleton_iff, squareTorusMk_eq_corner_iff
    ⟨(lt_min (by linarith) (by norm_num)).le, (min_le_right _ _).trans (by norm_num)⟩
    ⟨le_rfl, zero_le_one⟩] at h
  have h1 : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have h2 : min (ε / 2) (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  rcases h.1 with h0 | h0 <;> linarith

/-- The punctured torus is connected. -/
theorem connectedSpace : ConnectedSpace PuncturedSquareTorus := by
  have hA : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Icc
  have hB : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    isPreconnected_Icc.prod isPreconnected_Ioo
  have hAB : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    IsPreconnected.union (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hA hB
  have himg := hAB.image _ continuous_squareTorusMk.continuousOn
  have hset : (fun p : ℝ × ℝ => squareTorusMk p.1 p.2) ''
      (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      {q : UnitAddCircle × UnitAddCircle | q ≠ squareTorusMk 0 0} := by
    rw [← Subtype.range_coe_subtype]
    erw [range_val_eq_image]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_Ioo, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · exact ⟨⟨h1.le, h2.le⟩, ⟨h3, h4⟩, fun hc => by rcases hc.1 with h | h <;> linarith⟩
      · exact ⟨⟨h1, h2⟩, ⟨h3.le, h4.le⟩, fun hc => by rcases hc.2 with h | h <;> linarith⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hc⟩
      by_cases hx : x = 0 ∨ x = 1
      · right
        have hy : ¬(y = 0 ∨ y = 1) := fun hy => hc ⟨hx, hy⟩
        push Not at hy
        exact ⟨⟨h1, h2⟩, lt_of_le_of_ne h3 (Ne.symm hy.1), lt_of_le_of_ne h4 hy.2⟩
      · left
        push Not at hx
        exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm hx.1), lt_of_le_of_ne h2 hx.2⟩, h3, h4⟩
  rw [hset] at himg
  have : PreconnectedSpace PuncturedSquareTorus := Subtype.preconnectedSpace himg
  exact ⟨exists_val_eq_centre.nonempty⟩

/-! ### The curves `X₁`, `X₂`, `X₃` -/

/-- `X₁` is the vertical circle of the torus with abscissa `1/2`. -/
theorem mem_curveX1_iff (p : PuncturedSquareTorus) :
    p ∈ curveX1 ↔ p.1.1 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · rintro ⟨y, -, hy⟩
    rw [← hy]
    rfl
  · intro h
    obtain ⟨y, hy, hy'⟩ := UnitAddCircle.exists_mem_Ico_coe_eq p.1.2
    exact ⟨y, Ico_subset_Icc_self hy, Prod.ext h.symm hy'⟩

/-- `X₂` is the horizontal circle of the torus with ordinate `1/2`. -/
theorem mem_curveX2_iff (p : PuncturedSquareTorus) :
    p ∈ curveX2 ↔ p.1.2 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · rintro ⟨x, -, hx⟩
    rw [← hx]
    rfl
  · intro h
    obtain ⟨x, hx, hx'⟩ := UnitAddCircle.exists_mem_Ico_coe_eq p.1.1
    exact ⟨x, Ico_subset_Icc_self hx, Prod.ext hx' h.symm⟩

/-- `X₃` is the circle of slope `1` on the torus given by `x - y = 1/2`. -/
theorem mem_curveX3_iff (p : PuncturedSquareTorus) :
    p ∈ curveX3 ↔ p.1.1 - p.1.2 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  constructor
  · rintro (⟨t, -, ht⟩ | ⟨t, -, ht⟩)
    · rw [← ht]
      show ((t + 1 / 2 : ℝ) : UnitAddCircle) - (t : UnitAddCircle) = _
      rw [← AddCircle.coe_sub]
      congr 1
      ring
    · rw [← ht]
      show ((t : ℝ) : UnitAddCircle) - ((t + 1 / 2 : ℝ) : UnitAddCircle) = _
      rw [← AddCircle.coe_sub, UnitAddCircle.coe_eq_coe_iff_exists_int]
      exact ⟨-1, by push_cast; ring⟩
  · intro h
    obtain ⟨x, hx, hx'⟩ := UnitAddCircle.exists_mem_Ico_coe_eq p.1.1
    obtain ⟨y, hy, hy'⟩ := UnitAddCircle.exists_mem_Ico_coe_eq p.1.2
    rw [← hx', ← hy', ← AddCircle.coe_sub, UnitAddCircle.coe_eq_coe_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    have h1 : (-2 : ℝ) < m := by rw [← hm]; linarith [hx.1, hy.2]
    have h2 : (m : ℝ) < 1 := by rw [← hm]; linarith [hx.2, hy.1]
    have h1' : -2 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    have hm' : m = -1 ∨ m = 0 := by omega
    rcases hm' with rfl | rfl
    · right
      push_cast at hm
      refine ⟨x, ⟨hx.1, by linarith [hy.2]⟩, Prod.ext hx' ?_⟩
      rw [← hy']
      show ((x + 1 / 2 : ℝ) : UnitAddCircle) = (y : UnitAddCircle)
      congr 1
      linarith
    · left
      push_cast at hm
      refine ⟨y, ⟨hy.1, by linarith [hx.2]⟩, Prod.ext ?_ hy'⟩
      rw [← hx']
      show ((y + 1 / 2 : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
      congr 1
      linarith

/-- `X₁` is a simple closed curve: the image of the circle under the topological embedding
`t ↦ (1/2, t)`, which runs once along the vertical segment `{1/2} × [0, 1]`. -/
theorem exists_isEmbedding_curveX1 :
    ∃ γ : UnitAddCircle → PuncturedSquareTorus, IsEmbedding γ ∧ range γ = curveX1 ∧
      ∀ t : ℝ, (γ t).1 = squareTorusMk (1 / 2) t := by
  have hne : ∀ t : UnitAddCircle, (((1 / 2 : ℝ) : UnitAddCircle), t) ≠ squareTorusMk 0 0 :=
    fun t h => UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.fst h)
  refine ⟨fun t => ⟨(((1 / 2 : ℝ) : UnitAddCircle), t), hne t⟩, ?_, ?_, fun t => rfl⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
    · intro t t' h
      exact congrArg (fun p : PuncturedSquareTorus => p.1.2) h
  · ext p
    rw [mem_curveX1_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro h
      exact ⟨p.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩

/-- `X₂` is a simple closed curve: the image of the circle under the topological embedding
`t ↦ (t, 1/2)`, which runs once along the horizontal segment `[0, 1] × {1/2}`. -/
theorem exists_isEmbedding_curveX2 :
    ∃ γ : UnitAddCircle → PuncturedSquareTorus, IsEmbedding γ ∧ range γ = curveX2 ∧
      ∀ t : ℝ, (γ t).1 = squareTorusMk t (1 / 2) := by
  have hne : ∀ t : UnitAddCircle, (t, ((1 / 2 : ℝ) : UnitAddCircle)) ≠ squareTorusMk 0 0 :=
    fun t h => UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.snd h)
  refine ⟨fun t => ⟨(t, ((1 / 2 : ℝ) : UnitAddCircle)), hne t⟩, ?_, ?_, fun t => rfl⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
    · intro t t' h
      exact congrArg (fun p : PuncturedSquareTorus => p.1.1) h
  · ext p
    rw [mem_curveX2_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro h
      exact ⟨p.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩

/-- `X₃` is a simple closed curve: the image of the circle under the topological embedding
`t ↦ (t + 1/2, t)`.  For `t` in `[0, 1/2]` this is the first of the two segments of slope `1`, and
for `t = s + 1/2` with `s` in `[0, 1/2]` it is the point `(s + 1, s + 1/2)`, which is the point
`(s, s + 1/2)` of the second segment. -/
theorem exists_isEmbedding_curveX3 :
    ∃ γ : UnitAddCircle → PuncturedSquareTorus, IsEmbedding γ ∧ range γ = curveX3 ∧
      ∀ t : ℝ, (γ t).1 = squareTorusMk (t + 1 / 2) t := by
  have hne : ∀ t : UnitAddCircle, (t + ((1 / 2 : ℝ) : UnitAddCircle), t) ≠ squareTorusMk 0 0 := by
    intro t h
    have h2 : t = ((0 : ℝ) : UnitAddCircle) := congrArg Prod.snd h
    have h1 : t + ((1 / 2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := congrArg Prod.fst h
    rw [h2, AddCircle.coe_zero, zero_add] at h1
    exact UnitAddCircle.coe_one_half_ne_coe_zero h1
  refine ⟨fun t => ⟨(t + ((1 / 2 : ℝ) : UnitAddCircle), t), hne t⟩, ?_, ?_, fun t => rfl⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact Continuous.subtype_mk ((continuous_id.add continuous_const).prodMk continuous_id) _
    · intro t t' h
      exact congrArg (fun p : PuncturedSquareTorus => p.1.2) h
  · ext p
    rw [mem_curveX3_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact add_sub_cancel_left t _
    · intro h
      refine ⟨p.1.2, Subtype.ext (Prod.ext ?_ rfl)⟩
      show p.1.2 + ((1 / 2 : ℝ) : UnitAddCircle) = p.1.1
      rw [← h, add_sub_cancel]

/-- `X₁` and `X₂` cross in exactly one point, the centre of the square. -/
theorem image_val_curveX1_inter_curveX2 :
    Subtype.val '' (curveX1 ∩ curveX2) = {squareTorusMk (1 / 2) (1 / 2)} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact Prod.ext ((mem_curveX1_iff p).1 h1) ((mem_curveX2_iff p).1 h2)
  · rintro rfl
    obtain ⟨p, hp⟩ := exists_val_eq_centre
    exact ⟨p, ⟨(mem_curveX1_iff p).2 (by rw [hp]; rfl), (mem_curveX2_iff p).2 (by rw [hp]; rfl)⟩,
      hp⟩

/-- `X₁` and `X₃` cross in exactly one point, the image of the midpoints of the bottom and of the
top side. -/
theorem image_val_curveX1_inter_curveX3 :
    Subtype.val '' (curveX1 ∩ curveX3) = {squareTorusMk (1 / 2) 0} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h3⟩, rfl⟩
    rw [mem_curveX1_iff] at h1
    rw [mem_curveX3_iff, h1, sub_eq_iff_eq_add, left_eq_add] at h3
    exact Prod.ext h1 h3
  · rintro rfl
    have hne : squareTorusMk (1 / 2) 0 ≠ squareTorusMk 0 0 := fun h =>
      UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.fst h)
    refine ⟨⟨_, hne⟩, ⟨(mem_curveX1_iff _).2 rfl, (mem_curveX3_iff _).2 ?_⟩, rfl⟩
    show ((1 / 2 : ℝ) : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_zero, sub_zero]

/-- `X₂` and `X₃` cross in exactly one point, the image of the midpoints of the left and of the
right side. -/
theorem image_val_curveX2_inter_curveX3 :
    Subtype.val '' (curveX2 ∩ curveX3) = {squareTorusMk 0 (1 / 2)} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h2, h3⟩, rfl⟩
    rw [mem_curveX2_iff] at h2
    rw [mem_curveX3_iff, h2, sub_eq_iff_eq_add, ← two_nsmul, ← AddCircle.coe_nsmul] at h3
    refine Prod.ext (h3.trans ?_) h2
    show ((2 • (1 / 2 : ℝ) : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
    rw [UnitAddCircle.coe_eq_coe_iff_exists_int]
    exact ⟨1, by norm_num⟩
  · rintro rfl
    have hne : squareTorusMk 0 (1 / 2) ≠ squareTorusMk 0 0 := fun h =>
      UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.snd h)
    refine ⟨⟨_, hne⟩, ⟨(mem_curveX2_iff _).2 rfl, (mem_curveX3_iff _).2 ?_⟩, rfl⟩
    show ((0 : ℝ) : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_sub, UnitAddCircle.coe_eq_coe_iff_exists_int]
    exact ⟨-1, by norm_num⟩

/-- The three curves have no common point. -/
theorem curveX1_inter_curveX2_inter_curveX3 : curveX1 ∩ curveX2 ∩ curveX3 = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro ⟨h1, h2⟩ h3
  rw [mem_curveX1_iff] at h1
  rw [mem_curveX2_iff] at h2
  rw [mem_curveX3_iff, h1, h2, sub_self] at h3
  exact UnitAddCircle.coe_one_half_ne_coe_zero h3.symm

/-- `X₁` and `X₂` have exactly one common point. -/
theorem existsUnique_mem_curveX1_curveX2 :
    ∃! p : PuncturedSquareTorus, p ∈ curveX1 ∧ p ∈ curveX2 := by
  obtain ⟨p, hp⟩ := exists_val_eq_centre
  refine ⟨p, ⟨(mem_curveX1_iff p).2 (by rw [hp]; rfl), (mem_curveX2_iff p).2 (by rw [hp]; rfl)⟩,
    fun q hq => Subtype.ext ?_⟩
  rw [hp]
  exact Prod.ext ((mem_curveX1_iff q).1 hq.1) ((mem_curveX2_iff q).1 hq.2)

/-- `X₁` and `X₃` have exactly one common point. -/
theorem existsUnique_mem_curveX1_curveX3 :
    ∃! p : PuncturedSquareTorus, p ∈ curveX1 ∧ p ∈ curveX3 := by
  have h : ∀ q : PuncturedSquareTorus,
      q ∈ curveX1 ∧ q ∈ curveX3 ↔ q.1 = squareTorusMk (1 / 2) 0 := by
    intro q
    have := congrArg (fun s => q.1 ∈ s) image_val_curveX1_inter_curveX3
    simpa [Subtype.val_injective.mem_set_image] using this
  have hne : squareTorusMk (1 / 2) 0 ≠ squareTorusMk 0 0 := fun h =>
    UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.fst h)
  exact ⟨⟨_, hne⟩, (h _).2 rfl, fun q hq => Subtype.ext ((h q).1 hq)⟩

/-- `X₂` and `X₃` have exactly one common point. -/
theorem existsUnique_mem_curveX2_curveX3 :
    ∃! p : PuncturedSquareTorus, p ∈ curveX2 ∧ p ∈ curveX3 := by
  have h : ∀ q : PuncturedSquareTorus,
      q ∈ curveX2 ∧ q ∈ curveX3 ↔ q.1 = squareTorusMk 0 (1 / 2) := by
    intro q
    have := congrArg (fun s => q.1 ∈ s) image_val_curveX2_inter_curveX3
    simpa [Subtype.val_injective.mem_set_image] using this
  have hne : squareTorusMk 0 (1 / 2) ≠ squareTorusMk 0 0 := fun h =>
    UnitAddCircle.coe_one_half_ne_coe_zero (congrArg Prod.snd h)
  exact ⟨⟨_, hne⟩, (h _).2 rfl, fun q hq => Subtype.ext ((h q).1 hq)⟩

/-! ### The loop `P` around the puncture -/

/-- Two points of the plane whose coordinates differ by less than `1` have the same image only if
they are equal. -/
theorem squareTorusMk_eq_iff_of_abs_lt {x y x' y' : ℝ} (hx : |x - x'| < 1) (hy : |y - y'| < 1) :
    squareTorusMk x y = squareTorusMk x' y' ↔ x = x' ∧ y = y' := by
  simp only [squareTorusMk, Prod.mk.injEq, UnitAddCircle.coe_eq_coe_iff_of_abs_sub_lt_one hx,
    UnitAddCircle.coe_eq_coe_iff_of_abs_sub_lt_one hy]

/-- The circle of radius `1/4` around a corner of the square does not meet the removed point. -/
theorem squareTorusMk_cos_sin_ne (θ : ℝ) :
    squareTorusMk (Real.cos θ / 4) (Real.sin θ / 4) ≠ squareTorusMk 0 0 := by
  intro h
  have hc : |Real.cos θ / 4 - 0| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hs : |Real.sin θ / 4 - 0| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ]
  rw [squareTorusMk_eq_iff_of_abs_lt hc hs] at h
  have h0 := Real.cos_sq_add_sin_sq θ
  have h1 : Real.cos θ = 0 := by linarith [h.1]
  have h2 : Real.sin θ = 0 := by linarith [h.2]
  rw [h1, h2] at h0
  norm_num at h0

/-- `P` is a simple closed curve: the image of the circle under a topological embedding, which
runs once around the circle of radius `1/4` centred at a corner of the square, so at the missing
point. -/
theorem exists_isEmbedding_punctureLoop :
    ∃ γ : UnitAddCircle → PuncturedSquareTorus, IsEmbedding γ ∧ range γ = punctureLoop ∧
      ∀ t : ℝ, (γ t).1 =
        squareTorusMk (Real.cos (2 * Real.pi * t) / 4) (Real.sin (2 * Real.pi * t) / 4) := by
  let f : ℝ → PuncturedSquareTorus := fun t =>
    ⟨squareTorusMk (Real.cos (2 * Real.pi * t) / 4) (Real.sin (2 * Real.pi * t) / 4),
      squareTorusMk_cos_sin_ne _⟩
  have hper : Function.Periodic f 1 := by
    intro t
    refine Subtype.ext ?_
    show squareTorusMk (Real.cos (2 * Real.pi * (t + 1)) / 4)
      (Real.sin (2 * Real.pi * (t + 1)) / 4) =
        squareTorusMk (Real.cos (2 * Real.pi * t) / 4) (Real.sin (2 * Real.pi * t) / 4)
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hfc : Continuous f := by
    have h2 : Continuous fun t : ℝ =>
        (Real.cos (2 * Real.pi * t) / 4, Real.sin (2 * Real.pi * t) / 4) := by fun_prop
    exact Continuous.subtype_mk (continuous_squareTorusMk.comp h2) _
  refine ⟨hper.lift, ?_, ?_, fun t => rfl⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact (QuotientAddGroup.isQuotientMap_mk
        (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 hfc
    · intro a b
      induction a using QuotientAddGroup.induction_on with | _ s => ?_
      induction b using QuotientAddGroup.induction_on with | _ s' => ?_
      intro h
      have h' : squareTorusMk (Real.cos (2 * Real.pi * s) / 4) (Real.sin (2 * Real.pi * s) / 4) =
          squareTorusMk (Real.cos (2 * Real.pi * s') / 4) (Real.sin (2 * Real.pi * s') / 4) :=
        congrArg Subtype.val h
      have hc : |Real.cos (2 * Real.pi * s) / 4 - Real.cos (2 * Real.pi * s') / 4| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [Real.neg_one_le_cos (2 * Real.pi * s),
          Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * s'),
          Real.cos_le_one (2 * Real.pi * s')]
      have hs : |Real.sin (2 * Real.pi * s) / 4 - Real.sin (2 * Real.pi * s') / 4| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [Real.neg_one_le_sin (2 * Real.pi * s),
          Real.sin_le_one (2 * Real.pi * s), Real.neg_one_le_sin (2 * Real.pi * s'),
          Real.sin_le_one (2 * Real.pi * s')]
      rw [squareTorusMk_eq_iff_of_abs_lt hc hs] at h'
      have hang := Real.Angle.cos_sin_inj (θ := 2 * Real.pi * s) (ψ := 2 * Real.pi * s')
        (by linarith [h'.1]) (by linarith [h'.2])
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
      refine UnitAddCircle.coe_eq_coe_iff_exists_int.2 ⟨k, ?_⟩
      have hpi := Real.pi_pos
      have h0 : 2 * Real.pi * (s - s' - k) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h1 | h1
      · linarith
      · linarith
  · ext p
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ s => ?_
      exact ⟨2 * Real.pi * s, rfl⟩
    · rintro ⟨θ, hθ⟩
      refine ⟨((θ / (2 * Real.pi) : ℝ) : UnitAddCircle), Subtype.ext ?_⟩
      rw [← hθ]
      show squareTorusMk (Real.cos (2 * Real.pi * (θ / (2 * Real.pi))) / 4)
        (Real.sin (2 * Real.pi * (θ / (2 * Real.pi))) / 4) = _
      rw [mul_div_cancel₀ θ (by positivity)]

/-- The image in the punctured torus of the open disc of radius `1/4` around a corner of the
square: a disc around the missing point, without that point. -/
def puncturedDisc : Set PuncturedSquareTorus :=
  Subtype.val ⁻¹' ((fun p : ℝ × ℝ => squareTorusMk p.1 p.2) '' {p | p.1 ^ 2 + p.2 ^ 2 < 1 / 16})

/-- The map from the plane to the torus is open. -/
theorem isOpenMap_squareTorusMk : IsOpenMap fun p : ℝ × ℝ => squareTorusMk p.1 p.2 :=
  QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe

/-- The punctured disc is open. -/
theorem isOpen_puncturedDisc : IsOpen puncturedDisc :=
  (isOpenMap_squareTorusMk _ (isOpen_lt (by fun_prop) continuous_const)).preimage
    continuous_subtype_val

/-- The punctured disc together with the missing point is a neighbourhood of the missing point in
the torus. -/
theorem insert_image_val_puncturedDisc_mem_nhds :
    insert (squareTorusMk 0 0) (Subtype.val '' puncturedDisc) ∈ 𝓝 (squareTorusMk 0 0) := by
  have hU : IsOpen ((fun p : ℝ × ℝ => squareTorusMk p.1 p.2) '' {p | p.1 ^ 2 + p.2 ^ 2 < 1 / 16}) :=
    isOpenMap_squareTorusMk _ (isOpen_lt (by fun_prop) continuous_const)
  refine Filter.mem_of_superset (hU.mem_nhds ⟨(0, 0), by norm_num, rfl⟩) ?_
  intro q hq
  by_cases hq0 : q = squareTorusMk 0 0
  · exact Or.inl hq0
  · exact Or.inr ⟨⟨q, hq0⟩, hq, rfl⟩

/-- The punctured disc and the loop `P` together are the image of the closed disc of radius
`1/4`, without the missing point. -/
theorem puncturedDisc_union_punctureLoop :
    puncturedDisc ∪ punctureLoop = Subtype.val ⁻¹'
      ((fun p : ℝ × ℝ => squareTorusMk p.1 p.2) '' {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 16}) := by
  ext p
  constructor
  · rintro (⟨⟨x, y⟩, hxy, h⟩ | ⟨θ, h⟩)
    · exact ⟨(x, y), show x ^ 2 + y ^ 2 ≤ 1 / 16 from le_of_lt hxy, h⟩
    · refine ⟨(Real.cos θ / 4, Real.sin θ / 4), ?_, h⟩
      show (Real.cos θ / 4) ^ 2 + (Real.sin θ / 4) ^ 2 ≤ 1 / 16
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rcases lt_or_eq_of_le (show x ^ 2 + y ^ 2 ≤ 1 / 16 from hxy) with hlt | heq
    · exact Or.inl ⟨(x, y), hlt, h⟩
    · obtain ⟨θ, hc, hs⟩ := Real.exists_cos_eq_sin_eq (a := 4 * x) (b := 4 * y) (by nlinarith)
      refine Or.inr ⟨θ, ?_⟩
      show squareTorusMk (Real.cos θ / 4) (Real.sin θ / 4) = p.1
      rw [hc, hs, ← h]
      show squareTorusMk (4 * x / 4) (4 * y / 4) = squareTorusMk x y
      rw [mul_div_cancel_left₀ x (by norm_num), mul_div_cancel_left₀ y (by norm_num)]

/-- The punctured disc together with the loop `P` is closed in the punctured torus. -/
theorem isClosed_puncturedDisc_union_punctureLoop : IsClosed (puncturedDisc ∪ punctureLoop) := by
  rw [puncturedDisc_union_punctureLoop]
  exact ((isCompact_closedDisc_quarter.image continuous_squareTorusMk).isClosed).preimage
    continuous_subtype_val

/-- The loop `P` does not meet the punctured disc. -/
theorem disjoint_puncturedDisc_punctureLoop : Disjoint puncturedDisc punctureLoop := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨x, y⟩, hxy, h⟩ ⟨θ, hθ⟩
  have hxy' : x ^ 2 + y ^ 2 < 1 / 16 := hxy
  obtain ⟨hx, hy⟩ := abs_le_quarter_of_sq_add_sq_le hxy'.le
  rw [abs_le] at hx hy
  have h' : squareTorusMk x y = squareTorusMk (Real.cos θ / 4) (Real.sin θ / 4) := h.trans hθ.symm
  have hc : |x - Real.cos θ / 4| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, hx.1, hx.2]
  have hs : |y - Real.sin θ / 4| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ, hy.1, hy.2]
  rw [squareTorusMk_eq_iff_of_abs_lt hc hs] at h'
  rw [h'.1, h'.2] at hxy'
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The curve `X₁` lies outside the closed disc bounded by `P`. -/
theorem disjoint_curveX1_puncturedDisc_union_punctureLoop :
    Disjoint curveX1 (puncturedDisc ∪ punctureLoop) := by
  rw [puncturedDisc_union_punctureLoop, Set.disjoint_left]
  rintro p h1 ⟨⟨x, y⟩, hxy, h⟩
  rw [mem_curveX1_iff, ← h] at h1
  obtain ⟨m, hm⟩ := UnitAddCircle.coe_eq_coe_iff_exists_int.1 (show (x : UnitAddCircle) = _ from h1)
  obtain ⟨hx, -⟩ := abs_le_quarter_of_sq_add_sq_le hxy
  rw [abs_le] at hx
  have h1 : (-1 : ℝ) < m := by rw [← hm]; linarith [hx.1]
  have h2 : (m : ℝ) < 0 := by rw [← hm]; linarith [hx.2]
  have h1' : -1 < m := by exact_mod_cast h1
  have h2' : m < 0 := by exact_mod_cast h2
  omega

/-- The curve `X₂` lies outside the closed disc bounded by `P`. -/
theorem disjoint_curveX2_puncturedDisc_union_punctureLoop :
    Disjoint curveX2 (puncturedDisc ∪ punctureLoop) := by
  rw [puncturedDisc_union_punctureLoop, Set.disjoint_left]
  rintro p h1 ⟨⟨x, y⟩, hxy, h⟩
  rw [mem_curveX2_iff, ← h] at h1
  obtain ⟨m, hm⟩ := UnitAddCircle.coe_eq_coe_iff_exists_int.1 (show (y : UnitAddCircle) = _ from h1)
  obtain ⟨-, hy⟩ := abs_le_quarter_of_sq_add_sq_le hxy
  rw [abs_le] at hy
  have h1 : (-1 : ℝ) < m := by rw [← hm]; linarith [hy.1]
  have h2 : (m : ℝ) < 0 := by rw [← hm]; linarith [hy.2]
  have h1' : -1 < m := by exact_mod_cast h1
  have h2' : m < 0 := by exact_mod_cast h2
  omega

/-- The curve `X₃` lies outside the closed disc bounded by `P`. -/
theorem disjoint_curveX3_puncturedDisc_union_punctureLoop :
    Disjoint curveX3 (puncturedDisc ∪ punctureLoop) := by
  rw [puncturedDisc_union_punctureLoop, Set.disjoint_left]
  rintro p h1 ⟨⟨x, y⟩, hxy, h⟩
  rw [mem_curveX3_iff, ← h] at h1
  have h1' : ((x - y : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := h1
  obtain ⟨m, hm⟩ := UnitAddCircle.coe_eq_coe_iff_exists_int.1 h1'
  have hxy' : x ^ 2 + y ^ 2 ≤ 1 / 16 := hxy
  have hd : (x - y) ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (x + y)]
  have hd' : |x - y| ≤ 1 / 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [abs_le] at hd'
  have h2 : (-2 : ℝ) < m := by rw [← hm]; linarith [hd'.1]
  have h3 : (m : ℝ) < 1 := by rw [← hm]; linarith [hd'.2]
  have h2' : -2 < m := by exact_mod_cast h2
  have h3' : m < 1 := by exact_mod_cast h3
  have hm' : m = -1 ∨ m = 0 := by omega
  rcases hm' with rfl | rfl
  · push_cast at hm
    have : x - y = -1 / 2 := by linarith
    rw [this] at hd
    norm_num at hd
  · push_cast at hm
    have : x - y = 1 / 2 := by linarith
    rw [this] at hd
    norm_num at hd

/-- The loop `P` does not meet the curve `X₁`. -/
theorem disjoint_punctureLoop_curveX1 : Disjoint punctureLoop curveX1 :=
  (disjoint_curveX1_puncturedDisc_union_punctureLoop.mono_right subset_union_right).symm

/-- The loop `P` does not meet the curve `X₂`. -/
theorem disjoint_punctureLoop_curveX2 : Disjoint punctureLoop curveX2 :=
  (disjoint_curveX2_puncturedDisc_union_punctureLoop.mono_right subset_union_right).symm

/-- The loop `P` does not meet the curve `X₃`. -/
theorem disjoint_punctureLoop_curveX3 : Disjoint punctureLoop curveX3 :=
  (disjoint_curveX3_puncturedDisc_union_punctureLoop.mono_right subset_union_right).symm

/-- `P` encircles the puncture: the punctured torus without `P` is the union of two disjoint open
sets.  One of them, together with the missing point, is a neighbourhood of the missing point in
the torus; the other one contains the curves `X₁`, `X₂` and `X₃`. -/
theorem punctureLoop_separates :
    ∃ B E : Set PuncturedSquareTorus, IsOpen B ∧ IsOpen E ∧ Disjoint B E ∧ punctureLoopᶜ = B ∪ E ∧
      insert (squareTorusMk 0 0) (Subtype.val '' B) ∈ 𝓝 (squareTorusMk 0 0) ∧
        curveX1 ⊆ E ∧ curveX2 ⊆ E ∧ curveX3 ⊆ E := by
  refine ⟨puncturedDisc, (puncturedDisc ∪ punctureLoop)ᶜ, isOpen_puncturedDisc,
    isClosed_puncturedDisc_union_punctureLoop.isOpen_compl,
    disjoint_compl_right.mono_left subset_union_left, ?_,
    insert_image_val_puncturedDisc_mem_nhds,
    disjoint_curveX1_puncturedDisc_union_punctureLoop.subset_compl_right,
    disjoint_curveX2_puncturedDisc_union_punctureLoop.subset_compl_right,
    disjoint_curveX3_puncturedDisc_union_punctureLoop.subset_compl_right⟩
  ext p
  simp only [mem_compl_iff, mem_union, not_or]
  constructor
  · intro hp
    by_cases hB : p ∈ puncturedDisc
    · exact Or.inl hB
    · exact Or.inr ⟨hB, hp⟩
  · rintro (hB | ⟨-, hp⟩)
    · exact Set.disjoint_left.1 disjoint_puncturedDisc_punctureLoop hB
    · exact hp

/-! ### The loops around the punctures of the pillowcase -/

/-- On the four-punctured pillowcase, the image of a point of the rectangle `[0, 2] × [0, 1]` at
distance `1/4` from the corner `(0, 0)` lies on the loop around the puncture at that corner. -/
theorem fourPuncturedPillowcase_mem_punctureLoop_zero (p : Icc (0 : ℝ) 2 × Icc (0 : ℝ) 1)
    (q : FourPuncturedPillowcase) (hq : q.1 = Quot.mk _ p)
    (hp : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = 1 / 16) :
    q ∈ FourPuncturedPillowcase.punctureLoop 0 := by
  refine ⟨p, ⟨0, by simp, ?_⟩, hq.symm⟩
  simpa using hp

end Skein.SmallSurfaceSanity
