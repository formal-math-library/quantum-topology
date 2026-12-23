/-
Surfaces in a four-dimensional half-space, bounded by a link of Euclidean 3-space.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Surfaces in a half-space bounded by a link

Euclidean 3-space is the boundary of the half-space of the points of `ℝ³ × ℝ` of height at most `1`.
A link of `ℝ³` bounds surfaces in this half-space.  The half-space is the closed 4-ball without a
point of its boundary, so these surfaces are the same as those that the link bounds in the ball.

## Main definition

* `Published3.IsHalfSpaceSurface L S`: the set `S` is a compact surface, properly embedded in the
  half-space, with the boundary `L`.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The subset `S` of `ℝ³ × ℝ` is a **surface in the half-space** of the points of height at most
`1` with the boundary `L`, a link of `ℝ³` placed at the height `1`:

* `S` is compact;
* every point of `S` has a smooth chart of `ℝ³ × ℝ`, with values in `ℝ⁴`, that carries the
  half-space to the half-space `0 ≤ y₀` and the set `S` to the half-plane `0 ≤ y₀`, `y₂ = y₃ = 0`.
  So `S` is a smooth surface with boundary, exactly its boundary has the height `1`, and it is
  nowhere tangent to this level;
* the points of `S` of height `1` are those of `L`.

See more: standard notion (R. H. Fox and J. W. Milnor, Singularities of 2-spheres in 4-space and cobordism of knots)
Convention: the half-space lies below the height `1`; the link may have several components or none, the surface need be neither connected nor orientable and has no chosen orientation. -/
structure IsHalfSpaceSurface {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact S
  /-- The surface is smooth and properly embedded in the half-space. -/
  exists_chart : ∀ p ∈ S,
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ {q | q.2 ≤ 1}) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}
  /-- The boundary of the surface is the link. -/
  mem_top_iff : ∀ x, (x, (1 : ℝ)) ∈ S ↔ x ∈ L.carrier

end Published3
