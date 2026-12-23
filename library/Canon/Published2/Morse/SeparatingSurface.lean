/-
Surfaces that separate a Morse function and its gradient-like field.
-/
import Canon.Published2.Morse.GradientLike
import Canon.Published2.VectorField.TransversalSection
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Separating surfaces of a gradient-like field

A surface in a three-manifold separates a Morse function and its gradient-like field if it is
transverse to the field and cuts the manifold into two sides, one with the critical points of index
at most one and one with the others, so that the trajectories of the field cross it from the first
side to the second. On a closed connected manifold such a connected surface is a Heegaard surface.

## Main definition

* `Published2.Morse.IsSeparatingSurface I ι f ξ`: the embedded surface `ι` separates `(f, ξ)`.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E H S M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The embedding `ι` of the surface `S` in the three-manifold `M` **separates** the pair `(f, ξ)` of
a Morse function and a gradient-like field: the field is transverse to the surface, and the surface
is the common boundary of two sides of `M`, the first of which contains the critical points of index
at most one and the second the others. Every trajectory of the field that meets the surface crosses
it there from the first side to the second.

See more: jtz-naturality-mapping-class p.40 ; jtz-naturality-mapping-class p.41
Convention: `M` has no boundary, hence no sutures; `f` is Morse, with no birth-death points; the sides `U`, `V` are open, the interiors of the source's `M₋`, `M₊`; the direction of the crossing is not among the four conditions of the source, which says after them (p. 41) that the field is the outward normal of `M₋`; the orientation of the surface by the field is `Published2.VectorField.IsPositiveSection`. -/
structure IsSeparatingSurface [IsManifold (𝓡 3) ∞ M] (ι : S → M) (f : M → ℝ)
    (ξ : ∀ x : M, TangentSpace (𝓡 3) x) : Prop
    extends VectorField.IsTransversalSection I (𝓡 3) ι ξ where
  /-- The surface is embedded. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The field is gradient-like for the function. -/
  isGradientLike : IsGradientLike (𝓡 3) f ξ
  /-- The surface separates the critical points, and the trajectories of the field cross it from the
  side of the critical points of index at most one to the other side. -/
  exists_sides : ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (range ι)ᶜ ∧
    frontier U = range ι ∧ frontier V = range ι ∧
      (∀ p, IsCriticalPoint (𝓡 3) f p → if morseIndexB (𝓡 3) f p ≤ 1 then p ∈ U else p ∈ V) ∧
      ∀ γ : ℝ → M, IsMIntegralCurveAt γ ξ 0 → γ 0 ∈ range ι →
        ∀ᶠ t in 𝓝[>] 0, γ (-t) ∈ U ∧ γ t ∈ V

end Published2.Morse
