/-
Statements of the theorems of Detcherry, Kalfagianni and Yang on the Turaev–Viro invariants of
link complements.
-/
import Canon.ColoredJones.LinkFunction
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Hyperbolic.Volume
import Canon.Knot.BorromeanLink
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.FigureEight
import Canon.Knot.Hyperbolic
import Canon.Knot.Sphere
import Canon.TuraevViro.IdealTriangulation
import Canon.TuraevViro.Invariant
import Canon.TuraevViro.InvariantSO3
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Turaev–Viro invariants of link complements: statements

For a link `L` of the 3-sphere the complement is the interior of a compact complement `X`, the
sphere without an open tube around `L`.  An ideal triangulation of the complement is a gluing of
truncated tetrahedra with space `X`.  At an odd level `r` the root is `A = exp (πi/r)`.

* `TuraevViro.invariant_linkComplement_eq_sum_sq_coloredJones`: the Turaev–Viro invariant is
  `2^(n-1) η'_r²` times the sum of the squares of the absolute values of the coloured Jones
  polynomials at the root.
* `TuraevViro.tendsto_log_invariant_figureEightComplement`: the volume conjecture for the
  figure-eight knot, in the invariant over all colours.
* `TuraevViro.tendsto_log_invariantSO3_borromeanRingsComplement`: the volume conjecture for the
  Borromean rings, in the invariant over the even colours.
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro invariants of link complements as sums of squared coloured Jones values.** Let
`L` be a link of the 3-sphere with `n ≥ 1` components.  A compact complement of `L` has an ideal
triangulation, and `L` has coloured Jones functions: one for every framed link of `ℝ³` that
becomes isotopic to `L` in the sphere.  For an odd `r = 2m + 1 ≥ 3` and `A = exp (πi/r)` the state
sum over all the colours on every ideal triangulation of the complement is
`2^(n-1) (2 sin (2π/r) / √r)² ∑_i |J_i(A)|²`, the sum over the colours `i ∈ {1, …, m}ⁿ`; so it
does not depend on the triangulation, nor the absolute values on the framing.

Catalogue: qt-thm-w-turaevviro-invariants-of-link-complements-as-sum
Convention: L is smooth in S³, n ≥ 1; an ideal triangulation of S³ ∖ L is one of a compact complement by truncated tetrahedra; the state sum is the 6j one in Kauffman–Lins form (tetrahedral over trihedral coefficients, colours 0..r-2); J is not divided by the unknot; its variable T is A, so T⁴ = t.
First proved or stated (we believe): Detcherry–Kalfagianni–Yang (2018), Turaev–Viro invariants, colored Jones polynomials and volume. -/
theorem invariant_linkComplement_eq_sum_sq_coloredJones {n : ℕ} (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ X, L.IsCompactComplement X ∧ ∃ T : GluedTetrahedra ↥X, T.IsIdeal) ∧
      (∃ (L₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
          (J : (Fin n → ℕ) → LaurentPolynomial ℤ),
        L₀.toLink.toSphere.IsotopicB L ∧ ColoredJones.IsColoredJonesFunction L₀ J) ∧
      ∀ (m r : ℕ), 1 ≤ m → r = 2 * m + 1 →
        ∀ X, L.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X, T.IsIdeal →
          ∀ (L₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
            (J : (Fin n → ℕ) → LaurentPolynomial ℤ),
            L₀.toLink.toSphere.IsotopicB L → ColoredJones.IsColoredJonesFunction L₀ J →
              T.invariant r
                  (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
                ((2 ^ (n - 1) * (2 * Real.sin (2 * π / r) / Real.sqrt r) ^ 2 *
                  ∑ i ∈ Fintype.piFinset fun _ : Fin n => Finset.Icc 1 m,
                    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                      (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))
                      (J i)‖ ^ 2 : ℝ) : ℂ) := sorry

/-- **Turaev–Viro volume conjecture for the figure-eight knot complement.** Let `K` be the
figure-eight knot in the 3-sphere.  Its complement is hyperbolic, of volume about `2.02988`, and
has an ideal triangulation.  For odd `r ≥ 3` the Turaev–Viro state sum over all the colours at
`A = exp (πi/r)` has one value `v r` on all ideal triangulations of the complement, a positive
real number, and `(2π/r) log (v r)` tends to the volume as `r` tends to infinity through the odd
numbers.

Catalogue: qt-thm-w-turaevviro-volume-conjecture-for-the-figure-eigh
Convention: K is a smooth knot in S³ isotopic to the figure-eight knot of ℝ³ ⊂ S³; an ideal triangulation of S³ ∖ K is one of a compact complement by truncated tetrahedra; the state sum is in the form of Kauffman and Lins at A = exp(πi/r), A² = q.
First proved or stated (we believe): Detcherry–Kalfagianni–Yang (2018), Turaev–Viro invariants, colored Jones polynomials and volume. -/
theorem tendsto_log_invariant_figureEightComplement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    K.IsHyperbolic ∧
      |(Hyperbolic.volume ↥K.complement).toReal - 2.02988| < 0.00001 ∧
      (∃ X, K.IsCompactComplement X ∧ ∃ T : GluedTetrahedra ↥X, T.IsIdeal) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, K.IsCompactComplement X → ∀ T : GluedTetrahedra ↥X, T.IsIdeal →
          ∀ r : ℕ, Odd r → 3 ≤ r →
            T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
              (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := sorry

/-- **Turaev–Viro volume conjecture for the Borromean rings.** Let `B` be the Borromean rings in
the 3-sphere and let a compact complement of `B` be the sphere without an open tube around `B`.
The interior is hyperbolic and its volume is twice the volume of the regular ideal octahedron,
about `7.3277`.  For odd `r ≥ 3` the `SO(3)` state sum over the even colours at `A = exp (πi/r)`
has one value `v r` on all triangulations, possibly ideal, of all compact complements, a positive
real number, and `(2π/r) log (v r)` tends to the volume as `r` tends to infinity through the odd
numbers.

Catalogue: qt-thm-w-turaevviro-volume-conjecture-for-the-borromean-r
Convention: B is a smooth link in S³, the rings up to isotopy, relabelling and reversal of components; the state sum is in the form of Kauffman and Lins at A = exp(πi/r), A² = q, with η'_r² = (A² - A⁻²)²/(-r).
First proved or stated (we believe): Detcherry, Kalfagianni, Yang (2018), Turaev–Viro invariants, colored Jones polynomials and volume. -/
theorem tendsto_log_invariantSO3_borromeanRingsComplement
    (B : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hB : B.IsBorromeanRings) :
    B.IsHyperbolic ∧
      (Hyperbolic.volume ↥B.complement).toReal = 2 * UpperHalfSpace.volRegularIdealOctahedron ∧
      |(Hyperbolic.volume ↥B.complement).toReal - 7.3277| < 0.00005 ∧
      (∃ X, B.IsCompactComplement X ∧ Nonempty (GluedTetrahedra ↥X)) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, B.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥B.complement).toReal) := sorry

end TuraevViro
