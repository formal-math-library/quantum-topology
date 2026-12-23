/-
The oriented link of a plane curve singularity.
-/
import Canon.PlaneCurve.Germ
import Canon.Knot.Sphere

/-!
# The link of a plane curve singularity

The curve `f = 0` of a germ `f ∈ ℂ{x, y}` meets every small sphere about the origin in a link,
oriented as the boundary of the part of the complex curve in the ball.  The sphere of radius `ε`
is identified with the unit sphere of `ℝ⁴ = ℂ²` by the homothety of ratio `ε`, a point
`(p₀, p₁, p₂, p₃)` being `(p₀ + i p₁, p₂ + i p₃)`.

At a point `z` of the link with velocity `v` the vector `-i v` is tangent to the curve and
`(-i v, v)` is a positive basis of the tangent line; so `v` gives the orientation of the boundary,
outward vector first, exactly when `-i v` points out of the ball, that is when the imaginary part
of the Hermitian product `⟪z, v⟫`, linear in `v`, is positive.

## Main definitions

* `PlaneCurve.zeroLocus f ε`: the points of the unit sphere whose multiples by `ε` lie on the
  curve.
* `PlaneCurve.IsLinkAtRadius f ε L`: the oriented link `L` is the intersection of the curve
  with the sphere of radius `ε`, oriented as the boundary of the curve in the ball.
* `PlaneCurve.IsSingularityLink f L`: the oriented link `L` is the link of the singularity.
-/

open scoped Manifold ComplexConjugate

namespace PlaneCurve

/-- The two complex coordinates `(p₀ + i p₁, p₂ + i p₃)` of a point of `ℝ⁴`. -/
def complexCoords (p : EuclideanSpace ℝ (Fin 4)) : Fin 2 → ℂ :=
  ![⟨p 0, p 1⟩, ⟨p 2, p 3⟩]

/-- The intersection of the curve `f = 0` with the sphere of radius `ε`, drawn on the unit sphere:
the unit vectors `p` with `f (ε p) = 0`. -/
def zeroLocus (f : convergentSeries) (ε : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | eval f ((ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0)
    ((ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1) = 0}

/-- A curve on the sphere runs as the boundary of a complex curve in the ball does: the imaginary
part of the Hermitian product of the position and the velocity, linear in the velocity, is
positive at every time. -/
def IsPositiveCurve (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ t, 0 < (∑ j, conj (complexCoords (γ t) j) * complexCoords (deriv γ t) j).im

/-- The oriented link `L` is the intersection of the curve `f = 0` with the sphere of radius `ε`,
oriented as the boundary of the part of the curve in the ball: its points are those of
`zeroLocus f ε` and each of its components runs positively. -/
def IsLinkAtRadius (f : convergentSeries) (ε : ℝ) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  L.carrier = zeroLocus f ε ∧
    ∀ i, IsPositiveCurve fun t => (L i t : EuclideanSpace ℝ (Fin 4))

/-- The oriented link `L` of the 3-sphere is **the link of the singularity** at the origin of the
plane curve `f = 0`: for every sufficiently small `ε > 0` it is equivalent, as an oriented link,
to the intersection of the curve with the sphere of radius `ε`, oriented as the boundary of the
part of the complex curve in the ball.

See more: maulik-stable-pairs-homfly p.3
Convention: the sphere of radius `ε` is carried to the unit sphere of `ℝ⁴ = ℂ²` by a homothety; the orientation of the boundary puts the outward vector first; the relation is stated for every `f`, the sources' case being a reduced germ through the origin. -/
def IsSingularityLink (f : convergentSeries) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      IsLinkAtRadius f ε L' ∧ L'.Equivalent L

end PlaneCurve
