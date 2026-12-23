import Canon.Alexander.Module
import Canon.Knot.Basic
import Canon.TopManifold.SliceDisc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Knots with Alexander polynomial one are topologically slice

Freedman's theorem on knots with trivial Alexander polynomial: such a knot of the 3-sphere bounds
a locally flat disc in the 4-ball whose complement has the group of the unknotted disc.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace TopologicalFour

/-- **Knots with Alexander polynomial one are slice** (Freedman; Freedman–Quinn, Theorem 11.7B;
Garoufalidis–Teichner).  Let `K` be a smooth knot in the unit sphere `S³` of `ℝ⁴` such that `1`
is an Alexander polynomial of its complement.  Then `K` is the boundary of a slice disc `D` in
the closed unit ball `B⁴`: a locally flat proper topological disc.  The complement of `D` in the
ball is path connected and its fundamental group at each point is infinite cyclic.

Catalogue: qt-thm-w-step-alexander-polynomial-one-knots-are-slice -/
theorem exists_isSliceDisc_fundamentalGroup_mulEquiv_int
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.carrierᶜ (1 : ℤ[T;T⁻¹])) :
    ∃ D : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      TopManifold.IsSliceDisc D {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
          ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := sorry

end TopologicalFour
