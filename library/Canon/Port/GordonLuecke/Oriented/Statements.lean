/-
The oriented knot complement theorem, to be proved without the bridge: statement.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Topology.OrientationPreserving

/-!
# The oriented knot complement theorem, for an independent proof

Two piecewise linear knots in the 3-sphere with an orientation-preserving homeomorphism between
their complements are ambient isotopic.

The type of the theorem is that of
`Knot.plAmbientIsotopic_of_orientationPreserving_homeomorph_compl`, under a name of its own so
that it can have a proof resting on this library's lemmas only.  As there, the 3-sphere is the
unit sphere of Euclidean 4-space with the piecewise linear structure of the boundary of the cube,
a knot is a subset of it, and a knot complement has the subspace topology.
-/

open Metric

namespace Knot

/-- The oriented knot complement theorem of Gordon and Luecke.  Let `K₁` and `K₂` be piecewise
linear knots in the 3-sphere.  If some homeomorphism of the complement of `K₁` onto the complement
of `K₂` preserves the orientations inherited from the sphere, then the knots are ambient isotopic:
there is a piecewise linear homotopy of the sphere, a homeomorphism at each time, that maps `K₁`
onto itself at the start and onto `K₂` at the end.

Catalogue: qt-thm-w-port-gordon-luecke-oriented-complement-theorem -/
theorem plAmbientIsotopic_of_isOrientationPreserving_homeomorph_compl
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂)
    (h : ∃ f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ, Sphere.IsOrientationPreserving f) :
    PLAmbientIsotopic K₁ K₂ :=
  sorry

end Knot
