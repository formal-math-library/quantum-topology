import Canon.Lemmas.BorderedFloer.DoubledBoundaryTorus
import Canon.Lemmas.BorderedFloer.MoebiusCircle
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Lemmas.Manifold3.ThickSphere
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.TopologicalHaken
import Canon.Published2.ThreeManifold.BoundedIrreducible
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for irreducible 3-manifolds with boundary

The solid torus is one, and so are all Haken manifolds with non-empty boundary. The thickened
2-sphere is not irreducible, the 3-torus has no boundary, the product of the Möbius band with the
circle is not orientable, and the 3-sphere with a second copy of a torus attached as boundary is not
a Hausdorff space.
-/

namespace Published2.ThreeManifold.Sanity

open Manifold3

/-- A Haken manifold with non-empty boundary is an irreducible 3-manifold of this kind. -/
theorem isBoundedIrreducible_of_isTopologicalHaken {M : Type*} [TopologicalSpace M]
    (h : IsTopologicalHaken M) (h' : (TopManifold.boundary 3 M).Nonempty) :
    IsBoundedIrreducible M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h'⟩

/-- The solid torus is a compact, connected, orientable, irreducible 3-manifold with boundary. -/
theorem isBoundedIrreducible_solidTorus :
    IsBoundedIrreducible (Metric.closedBall (0 : ℂ) 1 × Circle) := by
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 (Metric.isConnected_closedBall zero_le_one)
  obtain ⟨h₁, h₂, h₃⟩ := CompactOrientableModels.solidTorus
  refine ⟨h₁, inferInstance, h₂, h₃, isIrreducible_closedBall_prod_circle, ?_⟩
  rw [TopManifold.boundary_solidTorus]
  exact ⟨(⟨1, by simp⟩, 1), norm_one⟩

/-- In the thickened 2-sphere the level `S² × {1/2}` bounds no ball. -/
theorem not_isBoundedIrreducible_thickSphere :
    ¬ IsBoundedIrreducible (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) := by
  intro h
  have hσ : Topology.IsOpenEmbedding unitInterval.sigmoid :=
    ⟨Topology.isEmbedding_sigmoid, unitInterval.range_sigmoid ▸ isOpen_Ioo⟩
  obtain ⟨f, hf, -, hr⟩ := h.isIrreducible _ (Topology.IsOpenEmbedding.id.prodMap hσ)
  refine ThickSphere.not_exists_isEmbedding_closedBall ⟨f, hf, hr.trans ?_⟩
  have h₀ : (unitInterval.sigmoid 0 : ℝ) = 1 / 2 := by
    rw [one_div]
    exact Real.sigmoid_zero
  ext ⟨x, t⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain rfl := congrArg Prod.snd hy
    exact h₀
  · exact fun ht => ⟨x, Prod.ext rfl (Subtype.ext (h₀.trans (Eq.symm ht)))⟩

/-- The 3-torus has no boundary. -/
theorem not_isBoundedIrreducible_threeTorus :
    ¬ IsBoundedIrreducible ((Circle × Circle) × Circle) := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty_boundary
  rw [TopManifold.boundary_torus_prod_circle] at hx
  exact hx

/-- The product of the Möbius band with the circle is not orientable. -/
theorem not_isBoundedIrreducible_moebiusCircle :
    ¬ IsBoundedIrreducible BorderedFloer.MoebiusCircle.Space :=
  fun h => BorderedFloer.MoebiusCircle.not_nonempty_orientation h.nonempty_orientation

/-- The 3-sphere with a second copy of a torus attached as boundary is not a manifold, as it is not
a Hausdorff space. -/
theorem not_isBoundedIrreducible_doubled :
    ¬ IsBoundedIrreducible BorderedFloer.SolidTorus.Doubled :=
  fun h => BorderedFloer.SolidTorus.not_t2Space_doubled h.isTopologicalManifold.2.1

end Published2.ThreeManifold.Sanity
