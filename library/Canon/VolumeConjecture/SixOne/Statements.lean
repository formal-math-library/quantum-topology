/-
Statement of the volume conjecture (Kashaev's form) for the knot `6_1`.
-/
import Canon.ColoredJones.OfLink
import Canon.Hyperbolic.Volume
import Canon.Kashaev.OfLink
import Canon.Knot.Complement
import Canon.Knot.Hyperbolic
import Canon.Knot.SmallTwistKnots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.EReal.Basic

/-!
# The volume conjecture for the knot `6_1`: statement

The knot `6_1`, the stevedore knot, is hyperbolic; its Kashaev invariants are the values of its
coloured Jones polynomials at roots of unity, and their growth rate is the hyperbolic volume of
the complement.

The knot is a smooth knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`, that is the knot `6_1`
in the sense of `Knot.IsSixOne`; its coloured Jones polynomial `J_N` is `ColoredJones.ofLink K N`,
and its Kashaev invariant `⟨K⟩_N` is `Kashaev.ofLink K N`.

* `VolumeConjecture.volumeConjecture_sixOne`: `K` is hyperbolic, `⟨K⟩_N` is a value of `J_N`, and
  `log |⟨K⟩_N| / N` converges to the hyperbolic volume of the complement of `K` divided by `2π`.
-/

open scoped Manifold

namespace VolumeConjecture

/-- **Volume conjecture for the knot `6_1`.** Let `K` be the knot `6_1` in the 3-sphere, let
`⟨K⟩_N` be its Kashaev invariant and `J_N` its coloured Jones polynomial for the `N`-dimensional
representation, with value `1` on the unknot.  Then `K` is a hyperbolic knot; for `N ≥ 2` the
number `⟨K⟩_N` is the value of `J_N` at the root of unity `exp (2πi/N)`; and `log |⟨K⟩_N| / N`
converges as `N → ∞`, with `2π` times the limit equal to the hyperbolic volume of the complement
of `K`.  In detail: the numbers `⟨K⟩_N` are nonzero for all large `N`, the sequence
`log |⟨K⟩_N| / N` has a limit `L`, and `2πL` is the volume, which is finite.

Catalogue: qt-thm-volume-conjecture-holds-for-the-6-1-knot
Convention: K is a smooth knot in S³, the unit sphere of ℝ⁴, that is the knot 6_1 (either mirror image, as in the knot table); ⟨K⟩_N is Kashaev.ofLink K N; J_N is ColoredJones.ofLink K N at T = exp(2πi/(4N)), T the fourth root of the source's variable.
First proved or stated (we believe): Ohtsuki, Yokota (2018), On the asymptotic expansions of the Kashaev invariant of the knots with 6 crossings; Murakami, Murakami (2001), The colored Jones polynomials and the simplicial volume of a knot [equality of Kashaev's invariant with the coloured Jones value]. -/
theorem volumeConjecture_sixOne
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsSixOne K) :
    K.IsHyperbolic ∧
      (∀ N : ℕ, 2 ≤ N →
        Kashaev.ofLink K N =
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ColoredJones.ofLink K N)) ∧
      (∀ᶠ N : ℕ in Filter.atTop, Kashaev.ofLink K N ≠ 0) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N)
          Filter.atTop (nhds L) ∧
        ((2 * Real.pi * L : ℝ) : EReal) =
          ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) := sorry

end VolumeConjecture
