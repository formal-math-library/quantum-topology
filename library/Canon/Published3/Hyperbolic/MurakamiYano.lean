/-
The equation for the critical points of Murakami and Yano's potential of a tetrahedron.
-/
import Canon.Published3.VolumeConjecture.SixJGrowth

/-!
# The critical points of Murakami and Yano's potential

Murakami and Yano express the volume of a hyperbolic tetrahedron with the dihedral angles `α` by the
values of a potential, a sum of eight dilogarithms in a complex variable `z`, at its critical
points. These points lie on the unit circle. On the circle the equation for them becomes an equation
between real numbers.

## Main definition

* `Published3.murakamiYanoCritical α y`: the difference of the two sides of this equation.
-/

noncomputable section

namespace Published3

open Real

/-- **The function for the critical points of Murakami and Yano's potential** of a tetrahedron with
the dihedral angles `α`. It is the product of `cos (y + (a + b + c) / 2)` over the triads `a, b, c`
of angles at edges with a common vertex, minus the product of `sin y` and of
`sin (y + (a + b + d + e) / 2)` over the quadruples of angles that leave out two opposite edges. If
none of these cosines and sines is zero, then the point `z = exp (2iy)` of the unit circle is a
critical point exactly if the function vanishes at `y`.

See more: standard notion (Ushijima, A volume formula for generalized hyperbolic tetrahedra,
arXiv:math/0309216, Theorem 1.1; Doyle and Leibon, 23040 symmetries of hyperbolic tetrahedra,
arXiv:math/0309187, Section 1.1.3 (after Murakami and Yano, 2005))
Convention: the opposite edges are `0` and `3`, `1` and `4`, `2` and `5`; the triads are `012`, `045`, `135` and `234`. -/
def murakamiYanoCritical (α : Fin 6 → ℝ) (y : ℝ) : ℝ :=
  ∏ i, cos (y + triangleHalfSum α i) - sin y * ∏ j, sin (y + quadrilateralHalfSum α j)

end Published3

end
