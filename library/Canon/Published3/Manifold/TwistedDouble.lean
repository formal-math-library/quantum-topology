import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Twisted doubles of `S² × D²`

Two copies of `S² × D²` are glued along a diffeomorphism of `S² × S¹`. The identity gives `S² × S²`
and the Gluck twist gives the other bundle of two-spheres over the two-sphere.

## Main definitions

* `Published3.IsTwistedDouble φ o`: the oriented manifold is glued from two copies of `S² × D²` by
  `φ`.
-/

open Function Metric Set
open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- A complex number as a vector of the plane. -/
def planeVector (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.re, z.im]

/-- The map `α` is an oriented tube about a two-sphere in the oriented 4-manifold `X`: a
diffeomorphism of `S² × ℝ²` onto an open subset of `X` that preserves orientation. -/
def IsSphereTube (o : Manifold.Orientation I X)
    (α : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X) : Prop :=
  IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) I ∞ α ∧ Injective α ∧
    ((Manifold.sphereOrientation 2).prod (.euclidean 2)).Preserves o α

/-- The oriented 4-manifold `X` is obtained by **gluing two copies of `S² × D²` along the
diffeomorphism `φ` of `S² × S¹`**; it is the double of `S² × D²` twisted by `φ`. In terms of the
open tubes `S² × ℝ²`: there are two tubes `α` and `β` in `X`, each of which covers everything but
the central sphere of the other one, and they overlap by `α (s, t θ) = β (s', (t θ')⁻¹)` for `t > 0`
and `(s', θ') = φ (s, θ)`. So the parts `t ≤ 1` of the two tubes cover `X` and meet in their
boundaries.

See more: standard notion (Gluck, The embedding of two-spheres in the four-sphere)
Convention: `φ` is to preserve orientation, since no oriented manifold is glued by a `φ` that reverses it; the circle of the second copy is run through backwards, so that the boundaries are identified with opposite orientations and the identity gives `S² × S²`. -/
def IsTwistedDouble (φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (o : Manifold.Orientation I X) : Prop :=
  ∃ α β, IsSphereTube o α ∧ IsSphereTube o β ∧
    (range α)ᶜ = β '' (univ ×ˢ {0}) ∧ (range β)ᶜ = α '' (univ ×ˢ {0}) ∧
    ∀ s (θ : Circle), ∀ t ∈ Ioi (0 : ℝ),
      α (s, planeVector (t * θ)) = β ((φ (s, θ)).1, planeVector (t * (φ (s, θ)).2)⁻¹)

end Published3
