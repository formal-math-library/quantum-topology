/-
Statement of the volume conjecture for torus knots.
-/
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Canon.Knot.Torus
import Canon.Manifold3.GeometricVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The volume conjecture for torus knots: statement

For a torus knot the coloured Jones polynomials at the roots of unity `exp (2πi/N)` grow
subexponentially, and the volume of the complement, which is Seifert fibred, vanishes: both sides
of the volume conjecture are zero.

A torus knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`, that is isotopic to
`Knot.torusKnot p q h` for coprime integers `p`, `q`; its coloured Jones polynomial `J_N(K)` is
`ColoredJones.ofLink K N`, a Laurent polynomial in the variable `q^{1/4}`.

* `VolumeConjecture.volumeConjecture_torusKnot`: `log |J_N(K; exp (2πi/N))| / N` tends to `0`, and
  the volume of the complement of `K` is `0`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Volume conjecture for torus knots.** Let `K` be a torus knot in the 3-sphere and let
`J_N(K; q)` be its coloured Jones polynomial for the `N`-dimensional representation, with value
`1` on the unknot.  Then `log |J_N(K; exp (2πi/N))| / N` tends to `0` as `N → ∞`; as the volume of
the complement of `K` is `0` as well, the volume conjecture holds for `K`.  In detail: the values
`J_N(K; exp (2πi/N))` are nonzero for all large `N`, the sequence `log |J_N(K; exp (2πi/N))| / N`
tends to `0`, and the volume is `0`.

Catalogue: qt-lem-volume-conjecture-for-torus-knots
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴, isotopic to T(p,q), p, q coprime (unknots included); J_N(K) is ColoredJones.ofLink K N in T, the fourth root of the source's variable, at T = exp(2πi/(4N)); its values are nonzero for large N.
First proved or stated (we believe): Kashaev, Tirkkonen (2000), Proof of the volume conjecture for torus knots. -/
theorem volumeConjecture_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB (Knot.torusKnot p q h)) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
              (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N)‖ / N)
        Filter.atTop (nhds 0) ∧
      Manifold3.jsjVolume ↥K.complement = 0 := sorry

end VolumeConjecture
