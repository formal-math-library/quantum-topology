/-
Convergent power series in two variables that are regular in the second one.
-/
import Canon.PlaneCurve.Germ
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Series regular in `y`

The Weierstrass preparation theorem is about convergent series `f(x, y)` that do not vanish on the
line `x = 0`: such a series is a unit times a polynomial in `y`, and the degree of the polynomial is
the order of `f(0, y)`.

## Main definition

* `Published2.PlaneGerm.IsYRegular n f`: the series `f(0, y)` has order `n`.
-/

namespace Published2.PlaneGerm

/-- The convergent series `f(x, y)` is **regular of order `n`** in `y`: the power series `f(0, y)`
has order exactly `n`, so that `f(0, y) = c y ^ n + …` with `c ≠ 0`.

Original citation: Grauert, Remmert, Coherent Analytic Sheaves.
See more: standard notion (Belotto da Silva, Curmi, Rond, A proof of A. Gabrielov's rank theorem,
arXiv:2008.13130, Section 1.2.5 (Weierstrass preparation theorem); Schnell, Complex Manifolds)
Convention: two variables, at the origin. For `n = 0` the series has a nonzero value at the origin, so it is a unit. -/
def IsYRegular (n : ℕ) (f : PlaneCurve.convergentSeries) : Prop :=
  (PowerSeries.mk fun k => MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) k) f.1).order = n

end Published2.PlaneGerm
