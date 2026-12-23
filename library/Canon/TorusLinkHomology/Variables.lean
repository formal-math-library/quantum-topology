import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The variables `q`, `a`, `t` of Elias and Hogancamp

Triply graded homology has three gradings: the internal degree of the bimodules, the Hochschild
degree and the homological degree, written with formal variables `Q`, `A`, `T`.  Elias and
Hogancamp write their Poincaré series in the variables `q = Q²`, `a = Q⁻²A` and `t = T²Q⁻²`.
A series `f` in `q`, `a`, `t` therefore stands for the series `f(Q², Q⁻²A, T²Q⁻²)` in `Q`, `A`, `T`,
and `EliasHogancamp.qatCoeff f i j k` is the coefficient of `Q ^ i * A ^ j * T ^ k` in it.  To say
that a trigraded space has Poincaré series `f` is to say that its piece of degree `(i, j, k)` has
dimension `qatCoeff f i j k` for all integers `i`, `j`, `k`.
-/

namespace EliasHogancamp

/-- The exponents `(d, e, g)` of the monomial `q ^ d * a ^ e * t ^ g` that the substitution
`q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²` turns into `Q ^ i * A ^ j * T ^ k`, if there is one: it exists
when `j ≥ 0`, `k ≥ 0`, `i` and `k` are even and `i + 2j + k ≥ 0`, and then `e = j`, `g = k / 2` and
`d = (i + 2j + k) / 2`. -/
def qatIndex (i j k : ℤ) : Option (ℕ × ℕ × ℕ) :=
  if 0 ≤ j ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * j + k then
    some (((i + 2 * j + k) / 2).toNat, j.toNat, (k / 2).toNat)
  else none

/-- The coefficient of `Q ^ i * A ^ j * T ^ k` in `f(Q², Q⁻²A, T²Q⁻²)`, for a power series `f` in `q`
over `ℤ[a, t]`: the coefficient of `q ^ d * a ^ e * t ^ g` in `f` when
`(i, j, k) = (2d - 2e - 2g, e, 2g)` for natural numbers `d`, `e`, `g`, and `0` for all other
`(i, j, k)`, since only these monomials in `Q`, `A`, `T` arise from monomials in `q`, `a`, `t`.
Here `Q` carries the internal degree, `A` the Hochschild degree and `T` the homological degree.
A trigraded space has Poincaré series `f` in the variables `q`, `a`, `t` when its part of degree
`(i, j, k)` has dimension `qatCoeff f i j k` for all integers `i`, `j`, `k`.

See more: elias-hogancamp-torus-link-homology p.14
Convention: `a = X 0`, `t = X 1`, `q` is the series variable; `q ^ d * a ^ e * t ^ g` is read as `Q ^ (2d - 2e - 2g) * A ^ e * T ^ (2g)`; only whole powers of `t` occur, as in the series `f_v`; the value is `0` at the exponents `(i, j, k)` that no monomial reaches, where the substituted series has no term.
-/
noncomputable def qatCoeff (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j k : ℤ) : ℤ :=
  match qatIndex i j k with
  | some (d, e, g) =>
    MvPolynomial.coeff (Finsupp.single 0 e + Finsupp.single 1 g) (PowerSeries.coeff d f)
  | none => 0

end EliasHogancamp
