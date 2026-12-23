/-
The holomorphic differentials of a hyperelliptic Riemann surface.
-/
import Canon.Published2.Hyperelliptic.Model
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The holomorphic differentials of a hyperelliptic surface

On the hyperelliptic surface `y ^ 2 = p(x)` of genus `g` the differentials `A(x) dx / y` are
holomorphic for the polynomials `A` of degree less than `g`.  At the points where `y = 0` such a
differential is `2 A(x) dy / p'(x)`, because `2 y dy = p'(x) dx`.  Near the points at infinity it is
`-B(u) du / v` with `u = 1 / x`, `v = y / x ^ (g + 1)` and `B(u) = u ^ (g - 1) A(1 / u)`.

## Main definition

* `Published2.Hyperelliptic.differential h A`: the differential `A(x) dx / y`.
-/

open Polynomial Manifold

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- The coefficient of `A(x) dx / y` at the point `z` of an affine piece with the equation
`y ^ 2 = p(x)`, in the chart at `z`.  Where `y = 0` it is that of `2 A(x) dy / p'(x)`. -/
noncomputable def pieceCoeff (p A : ℂ[X]) (x y : S → ℂ) (z : S) : ℂ :=
  if y z = 0 then 2 * A.eval (x z) / p.derivative.eval (x z) *
    deriv (y ∘ (extChartAt 𝓘(ℂ) z).symm) (extChartAt 𝓘(ℂ) z z)
  else A.eval (x z) / y z * deriv (x ∘ (extChartAt 𝓘(ℂ) z).symm) (extChartAt 𝓘(ℂ) z z)

open Classical in
/-- The holomorphic differential `A(x) dx / y` on the hyperelliptic surface with the equation
`y ^ 2 = p(x)`, for a polynomial `A` of degree less than the genus `g`.  At the points at infinity,
which lie outside `U`, it is `-B(u) du / v` with `B(u) = u ^ (g - 1) A(1 / u)`.

Original citation: Farkas, Kra, Riemann Surfaces.
See more: Taylor, Notes on Compact Riemann Surfaces, Section 2, (2.8)-(2.11); Teleman, Riemann Surfaces
(Lent 2003 lecture notes)
See more: Taylor, Notes on Compact Riemann Surfaces, Section 2, (2.8)-(2.11); Teleman, Riemann Surfaces
(Lent 2003 lecture notes)
Convention: a differential is given by its coefficient at each point, in the preferred chart there. -/
noncomputable def differential [RiemannSurface S] {E : Equation g} {U V : Set S} {x y u v : S → ℂ}
    (_ : IsModel E U V x y u v) (A : degreeLT ℂ g) (z : S) : ℂ :=
  if z ∈ U then pieceCoeff E.1 A x y z
  else -pieceCoeff E.atInfinity.1 (A.1.reflect (g - 1)) u v z

end Published2.Hyperelliptic
