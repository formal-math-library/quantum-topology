import Canon.Skein.CharacterVariety.Casson

noncomputable section

open Set Topology
open scoped Manifold

namespace BoundaryGluing.Widening

/-- The boundary plane `{x₀ = 0}` of the closed half-space `ℍ³ = {x ∈ ℝ³ | x₀ ≥ 0}`. -/
def plane : Set (EuclideanHalfSpace 3) :=
  {x | (Subtype.val x : EuclideanSpace ℝ (Fin 3)) 0 = 0}

/-- The height `x ↦ x₀` on the closed half-space. -/
def height (x : EuclideanHalfSpace 3) : ℝ :=
  (Subtype.val x : EuclideanSpace ℝ (Fin 3)) 0

/-- The height on the closed half-space is continuous. -/
theorem continuous_height : Continuous height :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The point `(t, 0, 0)` of the closed half-space, for `t ≥ 0`. -/
def axisPoint (t : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 3 :=
  ⟨EuclideanSpace.single 0 t, by simpa using ht⟩

/-- The height of `(t, 0, 0)` is `t`. -/
theorem height_axisPoint (t : ℝ) (ht : 0 ≤ t) : height (axisPoint t ht) = t := by
  simp [height, axisPoint]

/-- The manifold boundary of `ℍ³`, charted over itself, is the plane `{x₀ = 0}`. -/
theorem boundary_eq : (𝓡∂ 3).boundary (EuclideanHalfSpace 3) = plane := by
  ext x
  change (Subtype.val x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (range (𝓡∂ 3)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The plane `{x₀ = 0}` is closed in `ℍ³`. -/
theorem isClosed_plane : IsClosed plane :=
  isClosed_eq continuous_height continuous_const

/-- The inclusion of the boundary plane into `ℍ³`. -/
def incl : C(plane, EuclideanHalfSpace 3) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the boundary plane is a closed embedding. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding incl :=
  isClosed_plane.isClosedEmbedding_subtypeVal

/-- The inclusion of the boundary plane has range the manifold boundary of `ℍ³`. -/
theorem range_incl : range incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [boundary_eq]
  exact Subtype.range_coe

/-- The instance: `ℍ³ ∪_{ℝ²} ℍ³`, two closed half-spaces glued by the identity of their common
boundary plane. -/
def halfSpaceGluing : BoundaryGluing plane (EuclideanHalfSpace 3) (EuclideanHalfSpace 3) where
  plus := incl
  minus := incl
  isClosedEmbedding_plus := isClosedEmbedding_incl
  isClosedEmbedding_minus := isClosedEmbedding_incl
  range_plus := range_incl
  range_minus := range_incl

/-- The signed height on the glued space: `x₀` on the first half-space, `-x₀` on the second;
well defined because the glued points have height `0`. -/
def signedHeight : halfSpaceGluing.Glued → ℝ :=
  Quot.lift (Sum.elim height fun y => -height y) (by
    rintro _ _ ⟨s, rfl, rfl⟩
    have hs : height (incl s) = 0 := s.2
    simp [halfSpaceGluing, hs])

/-- The signed height on the glued space is continuous. -/
theorem continuous_signedHeight : Continuous signedHeight :=
  continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_height, continuous_height.neg⟩)

/-- The closed half-space is not compact: its height is unbounded. -/
theorem not_compactSpace_halfSpace : ¬ CompactSpace (EuclideanHalfSpace 3) := by
  intro h
  obtain ⟨b, hb⟩ := (isCompact_range continuous_height).bddAbove
  have hb' := hb ⟨axisPoint (max b 0 + 1) (by positivity), rfl⟩
  rw [height_axisPoint] at hb'
  linarith [le_max_left b 0]

/-- The gluing surface, the plane `{x₀ = 0}`, is not compact. -/
theorem not_compactSpace_plane : ¬ CompactSpace plane := by
  intro h
  have hc : Continuous fun s : plane =>
      (Subtype.val (Subtype.val s) : EuclideanSpace ℝ (Fin 3)) 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨b, hb⟩ := (isCompact_range hc).bddAbove
  have hp : (⟨EuclideanSpace.single 1 (b + 1), by simp⟩ : EuclideanHalfSpace 3) ∈ plane := by
    show (EuclideanSpace.single (1 : Fin 3) (b + 1) : EuclideanSpace ℝ (Fin 3)) 0 = 0
    simp
  have hb' := hb ⟨⟨_, hp⟩, rfl⟩
  simp at hb'
  linarith

/-- The glued space `ℍ³ ∪_{ℝ²} ℍ³` is not compact: its signed height is unbounded above. -/
theorem not_compactSpace_glued : ¬ CompactSpace halfSpaceGluing.Glued := by
  intro h
  obtain ⟨b, hb⟩ := (isCompact_range continuous_signedHeight).bddAbove
  have hb' := hb ⟨Quot.mk _ (.inl (axisPoint (max b 0 + 1) (by positivity))), rfl⟩
  change height (axisPoint _ _) ≤ b at hb'
  rw [height_axisPoint] at hb'
  linarith [le_max_left b 0]

/-- The two copies of a point of the plane are one point of `ℍ³ ∪_{ℝ²} ℍ³`. -/
theorem glued_plus_eq_minus (s : plane) :
    (Quot.mk (GlueRel halfSpaceGluing.plus halfSpaceGluing.minus) (.inl (incl s)) :
      halfSpaceGluing.Glued) = Quot.mk _ (.inr (incl s)) :=
  Quot.sound ⟨s, rfl, rfl⟩

/-- The widening: `halfSpaceGluing` is a `BoundaryGluing` whose pieces, gluing surface
and glued space all fail the source's standing compactness. -/
theorem halfSpaceGluing_not_compact :
    ¬ CompactSpace (EuclideanHalfSpace 3) ∧ ¬ CompactSpace plane ∧
      ¬ CompactSpace halfSpaceGluing.Glued :=
  ⟨not_compactSpace_halfSpace, not_compactSpace_plane, not_compactSpace_glued⟩

end BoundaryGluing.Widening
