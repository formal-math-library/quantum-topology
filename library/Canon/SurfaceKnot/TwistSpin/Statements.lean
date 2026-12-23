/-
Statement: the quandle 3-cocycle invariant of the 2-twist-spun trefoil.
-/
import Canon.SurfaceKnot.TwistSpin
import Canon.SurfaceKnot.StateSum
import Canon.Algebra.Quandle.DihedralCocycle
import Canon.Knot.Standard
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The 2-twist-spun trefoil is not invertible: statement
-/

open scoped Manifold ContDiff
open Quandle Multiplicative

namespace SurfaceKnot

/-- **The quandle `3`-cocycle invariant shows that the 2-twist-spun trefoil is not invertible.**
The function `θ` is a `3`-cocycle of `R₃`.  For every arc in the half-space whose closure is a
trefoil, of either hand, the `2`-twist spin is a `2`-sphere with an orientation `K` such that `K`
is equivalent to some `2`-knot with a generic projection, every `2`-knot with a generic projection
that is equivalent to `K` has state sum `3 + 6t²`, every one equivalent to `-K` has `3 + 6t`, and
`K` is not invertible.

Catalogue: qt-thm-w-quandle-3-cocycle-invariant-shows-the-2-twist-sp
First proved or stated (we believe): Carter, Jelsovsky, Kamada, Langford, Saito (2003; announced 1999), Quandle cohomology and state-sum invariants of knotted curves and surfaces. -/
theorem twistSpunTrefoil_not_isInvertible (c : TwistSpinArc)
    (hc : c.knot.IsotopicB Knot.leftTrefoil ∨ c.knot.IsotopicB Knot.rightTrefoil) :
    IsThreeCocycle dihedralThreeCocycle ∧
      ∃ K : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsTwistSpin 2 c K ∧
          (∃ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            K.Equivalent L ∧ L.HasGenericProjection) ∧
          (∀ L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            L.HasGenericProjection →
              (K.Equivalent L → L.stateSum dihedralThreeCocycle =
                MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6) ∧
              (K.reverse.Equivalent L → L.stateSum dihedralThreeCocycle =
                MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6)) ∧
          ¬ K.IsInvertible :=
  sorry

end SurfaceKnot
