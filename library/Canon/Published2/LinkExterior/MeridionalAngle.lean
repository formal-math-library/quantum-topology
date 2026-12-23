/-
Maps from the exterior of a link to the circle that measure the meridional angle near the boundary.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.Complex.Circle

/-!
# The meridional angle near the boundary of a link exterior

A Seifert surface of a link is often found as a level set of a map from the exterior of the link to
the circle.  Near each boundary torus this map is the angle around the meridian.

## Main definition

* `Published2.LinkExterior.IsMeridionalAngle T θ`: near the boundary of the exterior of the tube `T`
  the map `θ` to the circle is the meridional angle.
-/

namespace Published2.LinkExterior

open scoped Manifold

/-- The map `θ` from the exterior of a link to the circle **is the meridional angle near the
boundary**: it is continuous and, at the points with disc coordinate `w` in a collar
`1 ≤ ‖w‖ < r` of the boundary tori, its value is the direction of `w`.  The exterior is that of a
given tube `T` about the link.

See more: standard textbooks
Convention: the angle is that of the disc coordinate of the tube, so it depends on the framing and the handedness of the tube; smoothness is a condition of its own. -/
def IsMeridionalAngle {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (θ : T.exterior → Circle) : Prop :=
  Continuous θ ∧ ∃ r > 1, ∀ (x : T.exterior) (i : Fin n) (t : ℝ) (w : ℂ),
    T i (t, w) = x → ‖w‖ < r → w = ‖w‖ * θ x

end Published2.LinkExterior
