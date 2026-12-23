import Canon.Lemmas.PL.Interval

/-!
# A slab as a piecewise-linear three-manifold with boundary

The slab `0 ≤ x₀ ≤ 1` of Euclidean three-space is charted over the closed half-space by two
charts: the inclusion near the face `x₀ = 0` and the affine reflection `x₀ ↦ 1 - x₀` near the face
`x₀ = 1`.  The coordinate change is that reflection, so the slab is a piecewise-linear
three-manifold with boundary, with two boundary planes.
-/

namespace PL

open Set Filter Topology
open scoped Manifold

section Slab

/-- The slab `0 ≤ x₀ ≤ 1` in Euclidean three-space. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 ≤ p 0 ∧ p 0 ≤ 1}

/-- The first vector of the standard basis of Euclidean three-space. -/
noncomputable def slabNormal : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The first coordinate of `slabNormal` is `1`. -/
theorem slabNormal_zero : slabNormal 0 = 1 := by simp [slabNormal]

/-- The coordinates of `slabNormal` other than the first are `0`. -/
theorem slabNormal_of_ne {i : Fin 3} (hi : i ≠ 0) : slabNormal i = 0 := by
  simp [slabNormal, hi]

/-- The affine reflection `p ↦ p + (1 - 2 p₀) e₀` of Euclidean three-space: it replaces the first
coordinate `p₀` by `1 - p₀` and exchanges the two faces of the slab. -/
noncomputable def slabFlip : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (2 : ℝ) • (EuclideanSpace.proj (0 : Fin 3)).smulRight slabNormal :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) slabNormal

/-- The reflection `slabFlip` sends `p` to `p + (1 - 2 p₀) e₀`. -/
theorem slabFlip_apply (p : EuclideanSpace ℝ (Fin 3)) :
    slabFlip p = p + (1 - 2 * p 0) • slabNormal := by
  simp [slabFlip, sub_smul, mul_smul]
  abel

/-- The reflection `slabFlip` replaces the first coordinate `p₀` by `1 - p₀`. -/
theorem slabFlip_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : slabFlip p 0 = 1 - p 0 := by
  rw [slabFlip_apply]
  simp [slabNormal_zero]
  ring

/-- The reflection `slabFlip` keeps the coordinates other than the first. -/
theorem slabFlip_apply_of_ne (p : EuclideanSpace ℝ (Fin 3)) {i : Fin 3} (hi : i ≠ 0) :
    slabFlip p i = p i := by
  rw [slabFlip_apply]
  simp [slabNormal_of_ne hi]

/-- The reflection `slabFlip` is an involution. -/
theorem slabFlip_slabFlip (p : EuclideanSpace ℝ (Fin 3)) : slabFlip (slabFlip p) = p := by
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [slabFlip_apply_zero, slabFlip_apply_zero]
    ring
  · rw [slabFlip_apply_of_ne _ hi, slabFlip_apply_of_ne _ hi]

/-- The reflection `slabFlip` is continuous. -/
theorem continuous_slabFlip : Continuous slabFlip :=
  AffineMap.continuous_of_finiteDimensional slabFlip

/-- The reflection `slabFlip` maps the slab into itself. -/
theorem slabFlip_mem_slab {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ slab) : slabFlip p ∈ slab := by
  obtain ⟨h0, h1⟩ := hp
  constructor <;> rw [slabFlip_apply_zero] <;> linarith

/-- The reflection of the slab exchanging its two faces, as a homeomorphism. -/
noncomputable def slabFlipHomeo : slab ≃ₜ slab where
  toFun p := ⟨slabFlip p.1, slabFlip_mem_slab p.2⟩
  invFun p := ⟨slabFlip p.1, slabFlip_mem_slab p.2⟩
  left_inv p := Subtype.ext (slabFlip_slabFlip p.1)
  right_inv p := Subtype.ext (slabFlip_slabFlip p.1)
  continuous_toFun := (continuous_slabFlip.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_slabFlip.comp continuous_subtype_val).subtype_mk _

/-- The point of Euclidean three-space obtained from `q` by cutting its first coordinate down to
at most `1`. -/
noncomputable def slabClip (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q + (min (q 0) 1 - q 0) • slabNormal

/-- The first coordinate of `slabClip q` is the smaller of `q₀` and `1`. -/
theorem slabClip_apply_zero (q : EuclideanSpace ℝ (Fin 3)) : slabClip q 0 = min (q 0) 1 := by
  simp [slabClip, slabNormal_zero]

/-- A point whose first coordinate is at most `1` is fixed by `slabClip`. -/
theorem slabClip_of_le {q : EuclideanSpace ℝ (Fin 3)} (hq : q 0 ≤ 1) : slabClip q = q := by
  simp [slabClip, min_eq_left hq]

/-- The map `slabClip` is continuous. -/
theorem continuous_slabClip : Continuous slabClip := by
  unfold slabClip
  fun_prop

/-- The map `slabClip` sends the closed half-space into the slab. -/
theorem slabClip_mem_slab (q : EuclideanHalfSpace 3) : slabClip q.1 ∈ slab :=
  ⟨by rw [slabClip_apply_zero]; exact le_min q.2 zero_le_one,
    by rw [slabClip_apply_zero]; exact min_le_right _ _⟩

/-- The chart of the slab near the face `x₀ = 0`: the inclusion into the closed half-space,
defined where `x₀ < 1`. -/
noncomputable def slabBottomChart : OpenPartialHomeomorph slab (EuclideanHalfSpace 3) where
  toFun p := ⟨p.1, p.2.1⟩
  invFun q := ⟨slabClip q.1, slabClip_mem_slab q⟩
  source := {p | p.1 0 < 1}
  target := {q | q.1 0 < 1}
  map_source' p hp := hp
  map_target' q hq := by
    change slabClip q.1 0 < 1
    rw [slabClip_of_le (le_of_lt hq)]
    exact hq
  left_inv' p hp := Subtype.ext (slabClip_of_le (le_of_lt hp))
  right_inv' q hq := Subtype.ext (slabClip_of_le (le_of_lt hq))
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
  continuousOn_invFun :=
    ((continuous_slabClip.comp continuous_subtype_val).subtype_mk slabClip_mem_slab).continuousOn

/-- The chart of the slab near the face `x₀ = 1`: the reflection `x₀ ↦ 1 - x₀` followed by the
inclusion into the closed half-space, defined where `0 < x₀`. -/
noncomputable def slabTopChart : OpenPartialHomeomorph slab (EuclideanHalfSpace 3) :=
  slabFlipHomeo.toOpenPartialHomeomorph ≫ₕ slabBottomChart

/-- The domain of the chart `slabTopChart` is the part `0 < x₀` of the slab. -/
theorem mem_slabTopChart_source {p : slab} : p ∈ slabTopChart.source ↔ 0 < p.1 0 := by
  simp only [slabTopChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
  change slabFlip p.1 0 < 1 ↔ _
  rw [slabFlip_apply_zero]
  constructor <;> intro h <;> linarith

/-- The slab `0 ≤ x₀ ≤ 1` with its two charts over the closed half-space. -/
noncomputable instance slabChartedSpace : ChartedSpace (EuclideanHalfSpace 3) slab where
  atlas := {slabBottomChart, slabTopChart}
  chartAt p := if p.1 0 < 1 then slabBottomChart else slabTopChart
  mem_chart_source p := by
    by_cases h : p.1 0 < 1
    · simp only [h, if_true]
      exact h
    · simp only [h, if_false]
      rw [mem_slabTopChart_source]
      linarith [p.2.2]
  chart_mem_atlas p := by
    by_cases h : p.1 0 < 1 <;> simp [h]

/-- The coordinate change from the chart `slabBottomChart` to the chart `slabTopChart` is the
reflection `slabFlip`. -/
theorem slabBottomChart_symm_trans_slabTopChart {q : EuclideanHalfSpace 3}
    (hq : q ∈ (slabBottomChart.symm ≫ₕ slabTopChart).source) :
    ((slabBottomChart.symm ≫ₕ slabTopChart) q).1 = slabFlip q.1 := by
  have h1 : q.1 0 < 1 := hq.1
  change slabFlip (slabClip q.1) = slabFlip q.1
  rw [slabClip_of_le (le_of_lt h1)]

/-- The coordinate change from the chart `slabTopChart` to the chart `slabBottomChart` is the
reflection `slabFlip`. -/
theorem slabTopChart_symm_trans_slabBottomChart {q : EuclideanHalfSpace 3}
    (hq : q ∈ (slabTopChart.symm ≫ₕ slabBottomChart).source) :
    ((slabTopChart.symm ≫ₕ slabBottomChart) q).1 = slabFlip q.1 := by
  have h1 : q.1 0 < 1 := by
    have h2 : q ∈ slabTopChart.target := hq.1
    simp only [slabTopChart, OpenPartialHomeomorph.trans_target, mem_inter_iff] at h2
    exact h2.1
  change slabFlip (slabClip q.1) = slabFlip q.1
  rw [slabClip_of_le (le_of_lt h1)]

/-- The slab is a piecewise-linear three-manifold with boundary: the coordinate change between
its two charts is an affine reflection. -/
theorem hasGroupoid_slab : HasGroupoid slab (plGroupoid (𝓡∂ 3)) := by
  refine hasGroupoid_plGroupoid_of_forall (𝓡∂ 3) ?_
  intro e he e' he' p hp
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact isAffineSelectionAt_symm_trans_self _ _ hp
  · refine isAffineSelectionAt_of_eventually_eq_affine slabFlip ?_
    filter_upwards [(slabBottomChart.symm ≫ₕ slabTopChart).open_source.mem_nhds hp] with q hq
    exact slabBottomChart_symm_trans_slabTopChart hq
  · refine isAffineSelectionAt_of_eventually_eq_affine slabFlip ?_
    filter_upwards [(slabTopChart.symm ≫ₕ slabBottomChart).open_source.mem_nhds hp] with q hq
    exact slabTopChart_symm_trans_slabBottomChart hq
  · exact isAffineSelectionAt_symm_trans_self _ _ hp

/-- The chart chosen at a point of the slab with `x₀ < 1` is the bottom chart. -/
theorem slab_chartAt_of_lt {p : slab} (h : p.1 0 < 1) :
    chartAt (EuclideanHalfSpace 3) p = slabBottomChart := by
  change (if p.1 0 < 1 then slabBottomChart else slabTopChart) = slabBottomChart
  rw [if_pos h]

/-- The chart chosen at a point of the slab with `x₀ = 1` is the top chart. -/
theorem slab_chartAt_of_not_lt {p : slab} (h : ¬ p.1 0 < 1) :
    chartAt (EuclideanHalfSpace 3) p = slabTopChart := by
  change (if p.1 0 < 1 then slabBottomChart else slabTopChart) = slabTopChart
  rw [if_neg h]

/-- The boundary of the slab consists of its two faces `x₀ = 0` and `x₀ = 1`. -/
theorem boundary_slab : (𝓡∂ 3).boundary slab = {p : slab | p.1 0 = 0 ∨ p.1 0 = 1} := by
  ext p
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, mem_ofPred_eq]
  by_cases h : p.1 0 < 1
  · have h1 : extChartAt (𝓡∂ 3) p p = p.1 := by
      rw [extChartAt, slab_chartAt_of_lt h]
      rfl
    rw [h1]
    constructor
    · intro h0
      exact Or.inl h0.symm
    · rintro (h0 | h0)
      · exact h0.symm
      · linarith
  · have h1 : extChartAt (𝓡∂ 3) p p = slabFlip p.1 := by
      rw [extChartAt, slab_chartAt_of_not_lt h]
      rfl
    have h2 : p.1 0 = 1 := le_antisymm p.2.2 (not_lt.mp h)
    rw [h1, slabFlip_apply_zero, h2]
    simp

end Slab

end PL
