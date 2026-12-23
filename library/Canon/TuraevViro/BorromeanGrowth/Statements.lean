/-
Statement of the Turaev–Viro volume conjecture for the complement of the Borromean rings.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Hyperbolic.Volume
import Canon.Knot.BorromeanLink
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.Hyperbolic
import Canon.TuraevViro.InvariantSO3
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Turaev–Viro volume conjecture for the Borromean rings: statement

The complement of the Borromean rings is taken as the compact manifold left when an open tubular
neighbourhood of the rings is removed.  Its `SO(3)` Turaev–Viro invariant of odd level `r` is the
state sum `TuraevViro.GluedTetrahedra.invariantSO3 T r A` over the even colours `0, 2, …, r - 3`
at `A = exp (πi/r)`, on an ideal or partially ideal triangulation `T`.

* `TuraevViro.tendsto_log_invariantSO3_borromeanRings`: the invariants do not depend on the
  triangulation, are positive, and `(2π/r) log TV_r` tends to the volume of the complement, twice
  the volume of the regular ideal octahedron.
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the Borromean rings.** Let `L` be the Borromean rings in
the 3-sphere.  Their complement is hyperbolic and its volume is twice the volume of the regular
ideal octahedron.  An exterior of `L` has an ideal triangulation.  For odd `r ≥ 3` the `SO(3)`
state sum at `A = exp (πi/r)` has one value `v r` on all triangulations of all exteriors of `L`, a
positive real number, and `(2π/r) log (v r)` tends to the volume as `r` tends to infinity through
the odd numbers.

Catalogue: qt-thm-w-turaevviro-volume-conjecture-for-the-borromean-r-2
Convention: L is a smooth link in S³ ⊂ ℝ⁴, the rings up to isotopy, relabelling and reversal; the SO(3) sum in Kauffman–Lins form at A = exp(πi/r), A² = q, η'_r² = (A² - A⁻²)²/(-r), without the factor 2^(b₂ - b₀); it is taken on the compact exterior, whose interior is the complement.
First proved or stated (we believe): Detcherry, Kalfagianni, Yang (2018), Turaev-Viro invariants, colored Jones polynomials and volume. -/
theorem tendsto_log_invariantSO3_borromeanRings
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hL : L.IsBorromeanRings) :
    L.IsHyperbolic ∧
      Hyperbolic.volume ↥L.complement =
        ENNReal.ofReal (2 * UpperHalfSpace.volRegularIdealOctahedron) ∧
      (∃ X, L.IsCompactComplement X ∧
        ∃ T : GluedTetrahedra ↥X, ∀ (t : T.Tet) (a : Fin 4), T.ideal t a) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, L.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥L.complement).toReal) := sorry

end TuraevViro
