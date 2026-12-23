import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Real.Sqrt

/-!
# Links in the double of the solid torus

The double of the solid torus `S¹ × D²` is `S¹ × S²`, the two copies of `D²` being the upper and
the lower hemisphere. Two sets in the solid torus, such as the ribbons of two framed links, give
one set in the double.
-/

noncomputable section

namespace SolidTorus

/-- The union in `S¹ × S²`, written inside `S¹ × ℂ × ℝ`, of `L` placed in the upper copy of the
solid torus `S¹ × D²` and of `L'` placed in the lower copy: a point `(z, w)` goes to
`(z, w, √(1 - ‖w‖²))` in the upper copy and to `(z, w, -√(1 - ‖w‖²))` in the lower one. Outside
`S¹ × D²` the square root is zero by convention, so only sets inside it are meant. -/
def doubleLink (L L' : Set (Circle × ℂ)) : Set (Circle × ℂ × ℝ) :=
  (fun p => (p.1, p.2, √(1 - ‖p.2‖ ^ 2))) '' L ∪ (fun p => (p.1, p.2, -√(1 - ‖p.2‖ ^ 2))) '' L'

end SolidTorus
