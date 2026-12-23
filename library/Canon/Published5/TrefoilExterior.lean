/-
The exterior of the trefoil, and the circles which fibre it.
-/
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.Torus
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Basic

/-!
# The exterior of the trefoil

The right-handed trefoil is the torus knot `T(2, 3)`.  On the unit sphere of `ℂ²` it is an orbit of
the action `θ • (z, w) = (θ ^ 3 z, θ ^ 2 w)` of the circle.  What remains of the oriented sphere when
an open tube around the trefoil is removed is a compact oriented manifold bounded by a torus, the
exterior of the trefoil.

The orbits of the action are circles which fibre the exterior.  All of them are run through once
but for the two axes `w = 0` and `z = 0`, the exceptional fibres, which are run through three times
and twice.  Without the exceptional fibres the fibration is the product of a pair of pants and a
circle.

## Main definitions

* `Published5.IsTrefoilExterior o ι`: the oriented manifold is the exterior of the trefoil.
* `Published5.IsTrefoilDrilling I φ`: the map parametrises the exterior of the trefoil, drilled along
  the exceptional fibres, by the product of a pair of pants and a circle.
-/

open scoped Manifold ContDiff
open Set Metric Manifold3.WeightedAction

namespace Published5

/-- The three-manifold `X` with the orientation `o` is the exterior of the trefoil, embedded in the
oriented three-sphere by `ι`: the map `ι` is a smooth embedding which preserves orientation, and its
image is what remains of the sphere when the interior of a tubular neighbourhood of the right-handed
trefoil is removed.  So `X` is compact and its boundary is a torus.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Friedl, Algebraic topology I - VI, Section 68.6 (exterior); Section 27.2 (trefoil))
Convention: the trefoil is the right-handed one, the torus knot `T(2, 3)`; the tubular neighbourhood is any smooth one. -/
structure IsTrefoilExterior {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (o : Manifold.Orientation (𝓡∂ 3) X)
    (ι : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι
  /-- It is a homeomorphism onto its image. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- Its differentials are isomorphisms which preserve orientation. -/
  preserves : o.Preserves (Manifold.sphereOrientation 3) ι
  /-- Its image is the sphere without an open tube around the trefoil. -/
  isCompactComplement : (Knot.torusKnot 2 3 (by decide)).IsCompactComplement (range ι)

/-- The map `φ` parametrises the exterior of the trefoil, drilled along its two exceptional fibres, by
the product of the surface `P` and the circle: `P` is a pair of pants, and `φ` is a diffeomorphism
onto the open set of the points `(z, w)` of the sphere which lie outside the trefoil and outside the
axes `z = 0` and `w = 0`.  It carries each circle into an orbit of the action
`θ • (z, w) = (θ ^ 3 z, θ ^ 2 w)`.

See more: standard notion (H. Seifert, Topologie dreidimensionaler gefaserter Räume)
Convention: in terms of interiors: a pair of pants is a sphere without three points, and the trefoil and the axes are removed in place of open tubes around them. -/
structure IsTrefoilDrilling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    (φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- The surface is a pair of pants. -/
  isOfType : Surface.IsOfType P 0 0 3
  /-- The map is smooth, and so are its local inverses. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (I.prod (𝓡 1)) (𝓡 3) ∞ φ
  /-- The map is injective. -/
  injective : Function.Injective φ
  /-- Its image is the complement of the trefoil and of the axes. -/
  range_eq : range φ = {x | x ∈ (Knot.torusKnot 2 3 (by decide)).complement ∧
    fstCoord x ≠ 0 ∧ sndCoord x ≠ 0}
  /-- The circles are fibres. -/
  isOrbit (b : P) (θ η : Circle) : IsOrbit 3 2 (φ (b, θ)) (φ (b, η))

end Published5
