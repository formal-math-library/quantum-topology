/-
Existence and uniqueness of the Elias–Hogancamp family.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Existence and uniqueness of the Elias–Hogancamp family

Statement of Propositions 1.5 and 4.21 of Elias and Hogancamp, *On the computation of torus link
homology*: three rules determine one power series `f_v(q, a, t)` for every binary sequence `v`.
-/

namespace EliasHogancamp

/-- **Elias–Hogancamp, Propositions 1.5 and 4.21.** Exactly one assignment `f` of a power series
in `q` over `ℤ[a, t]` to every binary sequence satisfies `f ∅ = 1`,
`f (v·1) = (t ^ |v| + a) f v` and `f (v·0) = q f (0·v) + f (1·v)` for all sequences `v`, where
`|v|` is the number of ones of `v`. The third rule is an equation of power series also when `v`
is a zero sequence, where `f (v·0)` stands on both of its sides.

Catalogue: qt-prop-existence-and-uniqueness-of-the-elias-hogancamp-family
Convention: true is the entry 1; a = X 0 and t = X 1 in MvPolynomial (Fin 2) ℤ; q = PowerSeries.X.
First proved or stated (we believe): Elias, Hogancamp (2016), On the computation of torus link homology. -/
theorem existsUnique_family :
    ∃! f : List Bool → PowerSeries (MvPolynomial (Fin 2) ℤ),
      f [] = 1 ∧
      (∀ v : List Bool, f (v ++ [true]) =
        PowerSeries.C (MvPolynomial.X 1 ^ v.count true + MvPolynomial.X 0) * f v) ∧
      (∀ v : List Bool, f (v ++ [false]) = PowerSeries.X * f (false :: v) + f (true :: v)) :=
  sorry

end EliasHogancamp
