/-
Positive Dehn twists: the twist to the left about a simple closed curve, as a mapping class.
-/
import Canon.Surface.DehnTwist

/-!
# Positive Dehn twists

Let `S` be an oriented smooth surface with a set `P` of marked points and let `c` be a simple
closed curve in `S` off `P`.  Slit `S` along `c` and turn a collar of one side once around: the
mapping class obtained is a Dehn twist about `c`.  There are two of them, inverse to each other,
according to the side to which a curve crossing `c` turns.  The *positive* Dehn twist `D_c` is
the one for which it turns to the left; on first homology it acts by
`γ ↦ γ + #(γ, c) • c`, where the algebraic intersection number counts a crossing by `+1` when
the tangents of `γ` and of `c`, in this order, form a positive basis.

The right-handed twist is `Surface.IsDehnTwist`; the positive twist is its inverse.  In the
annulus model of `Surface.IsDehnTwist` the annulus `Circle × [0, 1]` has the product orientation,
the angle first.  Read in the plane through `(θ, s) ↦ (1 + s) (cos θ, sin θ)` this is the
orientation opposite to that of the plane, in which the radius comes first, and for an annulus
with the orientation of the plane the same formula `(θ, s) ↦ (θ + 2π ρ(s), s)` is the positive
twist (`Surface.IsPositiveDehnTwist` of a band whose embedding reverses the product
orientation).

## Main definitions

* `Surface.IsPositiveDehnTwist o P c φ`: the mapping class `φ` of `(S, P)` is the positive Dehn
  twist about the curve `c`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The mapping class `φ` of the oriented surface `S` with marked points `P` is a **positive
Dehn twist** about the subset `c` of `S`: its inverse is a right-handed Dehn twist about `c` in
the sense of `Surface.IsDehnTwist`.  So `c` is a smoothly embedded simple closed curve off `P`
with an annular neighbourhood off `P`, and `φ` is the class of a diffeomorphism which is the
identity outside the annulus and turns the annulus once, to the left.

See more: standard textbooks
Convention: positive means left-handed: the inverse of the right-handed `Surface.IsDehnTwist`, whose annulus, the circle times the unit interval, has the product orientation, angle first, opposite to the plane's. On the torus the positive twist about `Circle × {w}` is the class of `(z, w) ↦ (z * w⁻¹, w)`. -/
def IsPositiveDehnTwist [T2Space S] (o : Manifold.Orientation I S) (P : Set S) (c : Set S)
    (φ : Mod o P) : Prop :=
  IsDehnTwist o P c φ⁻¹

end Surface
