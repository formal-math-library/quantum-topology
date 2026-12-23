/-
Statements of the expansions of the Kashaev invariants of small hyperbolic knots.
-/
import Canon.ColoredJones.OfLink
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Canon.Knot.CrossingNumber
import Canon.Knot.Hyperbolic
import Canon.Knot.PrimeLink
import Canon.Knot.SmallTwistKnots
import Canon.Knot.Sphere
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Expansions of the Kashaev invariants of small hyperbolic knots: statements

Ohtsuki and Yokota found the expansions of the Kashaev invariants `⟨K⟩_N` of the hyperbolic knots
with five, six and seven crossings to all orders in `1/N`.  The exponential rate `ς` is the
complex volume of the complement divided by `2π`.

The knot is a smooth knot `K` in the 3-sphere and its complement is oriented by the orientation
`oU` that the inclusion into the sphere preserves.

* `VolumeConjecture.ohtsuki_fiveTwo`: the knot `5_2`.
* `VolumeConjecture.ohtsukiYokota_sixCrossings`: the prime knots with six crossings.
* `VolumeConjecture.ohtsuki_sevenCrossings`: the hyperbolic knots with seven crossings.
-/

open scoped Manifold ContDiff Real

open Filter Asymptotics

namespace VolumeConjecture

/-- **Ohtsuki's expansion for the knot `5_2`.** Let `K` be the knot `5_2`, of either chirality.
It is hyperbolic, and there are `ς`, `w ≠ 0` and `κ i` with `2π ς = Vol + i c`, `c` a
representative of the Chern–Simons invariant of the complement, such that for every `d ≥ 1`
`⟨K⟩_N = exp (N ς) N^(3/2) w (1 + ∑_{i=1}^{d} κ i ħ^i + O(N^(-d-1)))`, `ħ = 2πi/N`.

Catalogue: qt-thm-w-asymptotic-expansion-of-the-kashaev-invariant-of
Convention: ⟨K⟩_N is J_N at Jones's t = exp(2πi/N), a positive crossing being right-handed; as ColoredJones.ofLink has the variable T with T⁴ = 1/t it is taken at T = exp(-2πi/(4N)); the complement carries the orientation induced from Manifold.sphereOrientation 3.
First proved or stated (we believe): Ohtsuki (2016), On the asymptotic expansion of the Kashaev invariant of the 5_2 knot. -/
theorem ohtsuki_fiveTwo
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFiveTwo K) (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧
      ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
        2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
        ∀ d : ℕ, 1 ≤ d →
          (fun N : ℕ =>
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N) /
                (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
            =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := sorry

/-- **The expansion of Ohtsuki and Yokota for the knots with six crossings.** Let `K` be a prime
knot of crossing number six: `6_1`, `6_2`, `6_3` or a mirror image of one of them.  It is
hyperbolic, and there are `ς`, `w ≠ 0` and `κ i` with `2π ς = Vol + i c`, `c` a representative of
the Chern–Simons invariant of the complement, such that for every `d ≥ 1`
`⟨K⟩_N = exp (N ς) N^(3/2) w (1 + ∑_{i=1}^{d} κ i ħ^i + O(ħ^(d+1)))`, `ħ = 2πi/N`.

Catalogue: qt-thm-w-asymptotic-expansion-of-the-kashaev-invariant-fo
Convention: prime, for the knot table lists prime knots and the two sums of two trefoils also have six crossings; ⟨K⟩_N is J_N at Jones's t = exp(2πi/N), so ColoredJones.ofLink at T = exp(-2πi/(4N)); the complement carries the orientation induced from Manifold.sphereOrientation 3.
First proved or stated (we believe): Ohtsuki, Yokota (2018), On the asymptotic expansions of the Kashaev invariant of the knots with 6 crossings. -/
theorem ohtsukiYokota_sixCrossings
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h6 : Knot.crossingNumber K₀ = 6) (hprime : K.IsPrime)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧
      ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
        2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
        ∀ d : ℕ, 1 ≤ d →
          (fun N : ℕ =>
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                  (ColoredJones.ofLink K N) /
                (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
            =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ (d + 1) := sorry

/-- **Ohtsuki's expansion for the hyperbolic knots with seven crossings.** Let `K` be a hyperbolic
knot of crossing number seven: `7_2`, …, `7_7` or a mirror image of one of them.  There are `ς`,
`w ≠ 0` and `κ i` such that `2π ς = Vol + i c`, `c` a representative of the Chern–Simons invariant
of the complement, so that `Re ς = Vol / 2π`, and for every `d ≥ 1` the difference of `⟨K⟩_N` and
`exp (N ς) N^(3/2) w (1 + ∑_{i=1}^{d} κ i ħ^i)`, `ħ = 2πi/N`, is
`O(|exp (N ς)| N^(3/2) N^(-d-1))`.

Catalogue: qt-thm-w-asymptotic-expansion-of-the-kashaev-invariant-fo-2
Convention: ⟨K⟩_N is J_N at Jones's t = exp(2πi/N), a positive crossing being right-handed, so ColoredJones.ofLink at T = exp(-2πi/(4N)); the complement carries the orientation induced from Manifold.sphereOrientation 3.
First proved or stated (we believe): Ohtsuki (2017), On the asymptotic expansions of the Kashaev invariant of hyperbolic knots with seven crossings. -/
theorem ohtsuki_sevenCrossings
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ = 7) (hhyp : K.IsHyperbolic)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    ∃ (ς : ℂ) (c : ℝ) (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oU c ∧
      2 * π * ς = (Hyperbolic.volume ↥K.complement).toReal + Complex.I * c ∧
      ς.re = (Hyperbolic.volume ↥K.complement).toReal / (2 * π) ∧
      ∀ d : ℕ, 1 ≤ d →
        (fun N : ℕ =>
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
                (ColoredJones.ofLink K N) -
            Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w *
              (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
          =O[atTop] fun N : ℕ =>
            ‖Complex.exp (N * ς)‖ * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (d + 1))⁻¹ := sorry

end VolumeConjecture
