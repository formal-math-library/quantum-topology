/-
The unknot as a round circle in a vertical plane.
-/
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# The round unknot

The height function on the unit circle of a vertical plane has one maximum and one minimum, the
least that a knot can have. This circle is the standard picture of the unknot where knots are put
in Morse position, as for the Kontsevich integral.

## Main definitions

* `Published2.roundUnknot`: the curve `s ↦ (cos s, 0, sin s)`.
-/

open scoped Manifold

noncomputable section

namespace Published2

/-- The **round unknot** in a vertical plane: the unit circle of the plane `y = 0` of `ℝ³`, run
from the first to the third coordinate axis, `s ↦ (cos s, 0, sin s)`. It is an unknot in Morse
position, on which the height, the third coordinate, has one maximum and one minimum.

See more: standard textbooks -/
def roundUnknot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => !₂[Real.cos s, 0, Real.sin s])
    (fun _ => Kontsevich.contDiff_roundCurve) (fun _ => Kontsevich.periodic_roundCurve)
    (fun _ => Kontsevich.deriv_roundCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, Kontsevich.roundCurve_injective h⟩)

end Published2

end
