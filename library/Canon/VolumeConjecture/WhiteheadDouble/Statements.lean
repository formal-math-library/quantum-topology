/-
Statement of the volume conjecture for Whitehead doubles of torus knots.
-/
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Canon.Knot.Torus
import Canon.Knot.WhiteheadDouble
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.GeometricVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The volume conjecture for Whitehead doubles of torus knots: statement

The untwisted Whitehead doubles of the torus knots `T(2, b)` are knots whose complement has one
hyperbolic piece and one Seifert fibred piece, and the volume conjecture holds for them: the
growth rate of the coloured Jones polynomials at the roots of unity `exp (2πi/N)` is `v₃` times
the simplicial volume of the complement.

The double is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`, that is a Whitehead
double of the torus knot `Knot.torusKnot 2 b h` in the sense of `Knot.IsWhiteheadDouble`, with
twisting parameter `0` and with one of the two clasp signs.  The sphere carries its standard
orientation; the untwisted doubles with either clasp are the same knots for the other
orientation.  The coloured Jones polynomial `J_N(K)` is `ColoredJones.ofLink K N`, a Laurent
polynomial in the variable `q^{1/4}`.

* `VolumeConjecture.volumeConjecture_whiteheadDouble`: `2π/N · log |J_N(K; exp (2πi/N))|` tends to
  `v₃ ‖K‖`, the sum `Manifold3.jsjVolume` of the hyperbolic volumes of the hyperbolic pieces of
  the torus decomposition of the complement of `K`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Volume conjecture for Whitehead doubles of torus knots.** Let `b` be an odd integer with
`|b| ≥ 3`, let `K` be an untwisted Whitehead double, with either clasp, of the torus knot
`T(2, b)` in the 3-sphere, and let `J_N(K; t)` be its coloured Jones polynomial for the
`N`-dimensional representation, with value `1` on the unknot.  Then
`2π/N · log |J_N(K; exp (2πi/N))|` tends, as `N → ∞`, to `v₃ ‖K‖`, where `‖K‖` is the simplicial
volume of the complement of `K` and `v₃` the volume of the regular ideal tetrahedron: the number
`v₃ ‖K‖` is the sum of the hyperbolic volumes of the hyperbolic pieces of the torus decomposition
of the complement, by `Manifold3.jsjVolume_complement_eq_v3_mul_openSimplicialVolume`.  In detail:
the values `J_N(K; exp (2πi/N))` are nonzero for all large `N` and the sequence converges, in the
extended reals, to `v₃ ‖K‖`.

For every knot that sum is `v₃` times Gromov's simplicial volume of the complement:
`RefinedNotions.jsjVolume_complement_eq_openSimplicialVolume`, and
`RefinedNotions.jsjVolume_complement_eq` for the compact exterior.

Catalogue: qt-thm-volume-conjecture-holds-for-whitehead-doubles-of-torus-knots
Convention: J_N(K; t) is ColoredJones.ofLink K N in T = t^(1/4), at T = exp(2πi/(4N)); v₃ ‖K‖ is the sum of the hyperbolic volumes of the hyperbolic pieces, Manifold3.jsjVolume, an extended real; b is odd; untwisted: twisting parameter 0; either clasp; K is a smooth knot; the orientation of S³ does not matter.
First proved or stated (we believe): Zheng (2007), Proof of the volume conjecture for Whitehead doubles of a family of torus knots. -/
theorem volumeConjecture_whiteheadDouble (b : ℤ) (h : Int.gcd 2 b = 1) (hb : 3 ≤ |b|)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∃ ε : Bool,
      Knot.IsWhiteheadDouble (Manifold.sphereOrientation 3) (Knot.torusKnot 2 b h) 0 ε K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          ((2 * Real.pi / N *
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (ColoredJones.ofLink K N)‖ : ℝ) : EReal))
        Filter.atTop
        (nhds ((Manifold3.jsjVolume ↥K.complement : ENNReal) : EReal)) := sorry

end VolumeConjecture
