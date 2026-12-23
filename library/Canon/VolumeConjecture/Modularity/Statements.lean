/-
Statements of the modularity of the Kashaev invariant of hyperbolic knots.
-/
import Canon.ColoredJones.OfLink
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Canon.Knot.CrossingNumber
import Canon.Knot.DoubleTwist
import Canon.Knot.Hyperbolic
import Canon.Knot.Sphere
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Modularity of the Kashaev invariant: statements

For a knot `K` the values `J_K(x)` of the coloured Jones polynomials at roots of unity make a
function of a rational number `x`.  Zagier conjectured that for a hyperbolic knot the quotient
`J_K (γ x) / J_K x`, `γ` in `SL(2, ℤ)`, has an expansion as `x` tends to infinity with bounded
denominator; Bettin and Drappeau proved this for the hyperbolic knots of at most seven crossings
other than `7_2`.

* `VolumeConjecture.zagierModularityConjecture`: the conjecture.
* `VolumeConjecture.bettinDrappeau_modularity`: the theorem for small knots.
-/

open scoped Manifold ContDiff Real MatrixGroups ComplexConjugate

open Filter Asymptotics

namespace VolumeConjecture

/-- **Zagier's modularity conjecture.** Let `K` be a hyperbolic knot.  There are one
representative `c` of the Chern–Simons invariant of its complement and, for each rational `α`, a
series `∑ φ α k ħ^k` with `φ α 0 ≠ 0` such that, for every `γ = (a b; c' d)` in `SL(2, ℤ)` with
`c' > 0`, with `V = i (Vol + i c)`, the same for all `γ`, and `ħ = 2πi/(c' x + d)`, as `x → +∞`
along the rationals with denominator at most `D`, `J (γ x)` is
`J x (2π/ħ)^(3/2) exp (V/(c' ħ))` times `∑_{k<n} φ (a/c') k ħ^k + O(ħ^n)`.  In particular, as
`J N = 1` at the positive integers `N`, the value `J (-1/N)`, the conjugate of `J (1/N)`, has the
expansion `(N/i)^(3/2) exp (V N/(2πi)) ∑ φ 0 k (2πi/N)^k`.

Catalogue: qt-thm-w-zagier-s-modularity-conjecture-for-the-kashaev-i
Convention: the mirror convention is that of ColoredJones.ofLink, whose q is the inverse of Jones's t, evaluated at T = exp(2πix/4), T⁴ = q; with it the complement has the orientation induced from Manifold.sphereOrientation 3.
First proved or stated (we believe): Zagier (2010), Quantum modular forms. -/
theorem zagierModularityConjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    ∃ (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧ (∀ α, φ α 0 ≠ 0) ∧
      (∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (n D : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ n) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                Complex.exp (Complex.I *
                    ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) /
                  ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range n, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x)) ∧
      (∀ N : ℕ, 1 ≤ N → J (N : ℚ) = 1 ∧ J (-(1 : ℚ) / N) = conj (J ((1 : ℚ) / N))) ∧
      ∀ n : ℕ, ∃ E : ℕ → ℂ, (E =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ n) ∧
        ∀ᶠ N : ℕ in atTop,
          J (-(1 : ℚ) / N) = ((N : ℂ) / Complex.I) ^ (3 / 2 : ℂ) *
            Complex.exp (Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) *
              N / (2 * π * Complex.I)) *
            ((∑ k ∈ Finset.range n, φ 0 k * (2 * π * Complex.I / N) ^ k) + E N) := sorry

/-- **Bettin–Drappeau modularity theorem.** Let `K` be a hyperbolic knot of crossing number at
most seven other than `7_2` and its mirror image.  There are `V = i (Vol + i c)`, `c` a
representative of the Chern–Simons invariant of the complement, and for each rational `α` a series
`∑ φ α k ħ^k`, not zero, such that, for `γ = (a b; c' d)` in `SL(2, ℤ)` with `c' > 0` and
`ħ = 2πi/(c' x + d)`, as `x → +∞` along the rationals with denominator at most `D`, `J (γ x)` is
`J x (2π/ħ)^(3/2) exp (V/(c' ħ))` times `∑_{k<m} φ (a/c') k ħ^k + O(ħ^m)`.

Catalogue: qt-thm-w-modularity-of-the-kashaev-invariant-for-hyperbol
Convention: 7_2 is the double twist knot J(2, -5) or its mirror image J(-2, 5); the mirror convention is that of ColoredJones.ofLink, whose q is the inverse of Jones's t, evaluated at T = exp(2πix/4); with it the complement has the orientation induced from Manifold.sphereOrientation 3.
First proved or stated (we believe): Bettin, Drappeau (2019), Modularity and value distribution of quantum invariants of hyperbolic knots. -/
theorem bettinDrappeau_modularity
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic)
    (h72 : ¬ (Knot.IsDoubleTwist 2 (-5) K ∨ Knot.IsDoubleTwist (-2) 5 K))
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    ∃ (V : ℂ) (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧
      V = Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) ∧
      V.im = (Hyperbolic.volume ↥K.complement).toReal ∧ (∀ α, φ α ≠ 0) ∧
      ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
        ∃ E : ℚ → ℂ,
          (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
            (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
          ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
            J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
              J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
                Complex.exp (V / ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
                ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                  (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x) := sorry

end VolumeConjecture
