/-
Statement of the Turaev–Viro volume conjecture for the exterior of the figure-eight knot.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.Volume
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.FigureEight
import Canon.Knot.Hyperbolic
import Canon.Knot.Sphere
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Canon.TuraevViro.Invariant
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Turaev–Viro volume conjecture for the figure-eight knot exterior: statement

The exterior of the figure-eight knot is the 3-sphere without an open tubular neighbourhood of
the knot, `Knot.Link.IsCompactComplement`.  Its Turaev–Viro invariant of level `r` at `A` is the
state sum `TuraevViro.GluedTetrahedra.invariant T r A` over all the colours, on a partially ideal
triangulation `T`; here `r` is odd and `A = exp (πi/r)`, so that `q = A² = exp (2πi/r)`.

* `TuraevViro.tendsto_log_invariant_figureEight`: the invariants do not depend on the
  triangulation, are positive, and `(2π/r) log TV_r` tends to the volume `2 v₃` of the complement.
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the figure-eight knot.** Let `K` be the figure-eight knot
in the 3-sphere.  Its complement has a complete hyperbolic structure of finite volume and its
volume is `2 v₃`.  Every exterior of `K` is a compact orientable 3-manifold whose boundary is one
torus, and some exterior has a partially ideal triangulation.  For odd `r ≥ 3` the
Turaev–Viro state sum at `A = exp (πi/r)` has one value `v r` on all triangulations of all
exteriors of `K`, a positive real number, and `(2π/r) log (v r)` tends to the volume as `r` tends
to infinity through the odd numbers.

Catalogue: qt-thm-w-turaevviro-volume-conjecture-for-the-figure-eigh-2
Convention: K is a smooth knot in S³ ⊂ ℝ⁴ isotopic to the figure-eight knot of ℝ³ ⊂ S³; colour 2i stands for half-integer colour i; the sum is in Kauffman–Lins form, η_r² = (A² - A⁻²)²/(-2r); the volume is that of the interior of the exterior, the complement of K.
First proved or stated (we believe): Detcherry, Kalfagianni, Yang (2018), Turaev-Viro invariants, colored Jones polynomials and volume. -/
theorem tendsto_log_invariant_figureEight
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    K.IsHyperbolic ∧
      Hyperbolic.volume ↥K.complement = ENNReal.ofReal (2 * Hyperbolic.v3) ∧
      (∀ X, K.IsCompactComplement X →
        IsCompact X ∧ TopManifold.IsTopologicalManifold 3 ↥X ∧
          Nonempty (TopManifold.Orientation 3 ↥X) ∧
          Nonempty (↥(TopManifold.boundary 3 ↥X) ≃ₜ Circle × Circle)) ∧
      (∃ X, K.IsCompactComplement X ∧ Nonempty (GluedTetrahedra ↥X)) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, K.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := sorry

end TuraevViro
