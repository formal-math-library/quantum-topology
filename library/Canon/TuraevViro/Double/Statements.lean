/-
The Turaev–Viro invariant of a 3-manifold and the Reshetikhin–Turaev invariant of its double.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.Double
import Canon.Manifold.Orientation
import Canon.TuraevViro.StateSum
import Canon.WRT.SO3Components
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Turaev–Viro invariant as the Reshetikhin–Turaev invariant of the double

For a compact oriented 3-manifold `M` with boundary and an odd integer `r ≥ 3`, the SO(3)
Turaev–Viro invariant of `M` at `q = e^{2πi/r}` is `η_r^{-χ(M)}` times the SO(3)
Reshetikhin–Turaev invariant of the double of `M` at `e^{πi/r}`, up to a `2r`-th root of unity.
-/

open scoped Manifold ContDiff

namespace TuraevViro

/-- **The Turaev–Viro invariant as the Reshetikhin–Turaev invariant of the double** (Roberts;
Benedetti and Petronio).  Let `M` be a compact oriented 3-manifold with boundary, let `r ≥ 3` be
an odd integer, `A = e^{πi/r}` and `q = A² = e^{2πi/r}`.  Let the closed oriented 3-manifold `N`
be the double `M ∪ (-M)` of `M`: two copies of `M` glued along the boundary of `M`, the first
embedded by a map preserving and the second by a map reversing orientation.  Then
`TV_r(M, q) = η_r^{-χ(M)} RT_r(D(M), e^{πi/r})` up to a `2r`-th root of unity, where
`η_r = 2 sin(2π/r) / √r`.  Here `TV_r(M, q)` is the SO(3) state sum of a triangulation `T` of
`M`, ideal vertices allowed, and `RT_r(D(M), e^{πi/r})` is any value `z` of the SO(3)
Reshetikhin–Turaev invariant of `N`; the claim is that `TV_r = ζ η_r^{-χ(M)} z` for some `ζ`
with `ζ^{2r} = 1`.

Catalogue: qt-thm-turaev-viro-invariant-via-the-double-roberts-benedetti-petro
Convention: the double is any closed oriented smooth `N` with two maps exhibiting it as the oriented double `M ∪ (-M)` of `M`; the state sum is taken at the Kauffman variable `A = e^{πi/r}`, so `q = A² = e^{2πi/r}`, with no factor `2^{b₂-b₀}`; up to the anomaly means up to a factor `ζ`, `ζ^{2r} = 1`.
First proved or stated (we believe): Roberts (1995), Skein theory and Turaev-Viro invariants [closed manifolds]; Benedetti, Petronio (1996), On Roberts' proof of the Turaev-Walker theorem [boundary, SU(2)]; Detcherry, Kalfagianni, Yang (2018), Turaev-Viro invariants, colored Jones polynomials and volume [SO(3) version stated here]. -/
theorem turaevViroSO3_eq_zpow_mul_isSO3Value_double
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N)
    (j₀ j₁ : M → N) (hj : Manifold.IsDouble oM oN j₀ j₁)
    (T : GluedTetrahedra M)
    (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (z : ℂ) (hz : WRT.IsSO3ValueOfComponents r N oN z) :
    ∃ ζ : ℂ, ζ ^ (2 * r) = 1 ∧
      T.turaevViroSO3 r
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)) =
        ζ * ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
          (-AlgebraicTopology.eulerCharacteristic M) * z := sorry

end TuraevViro
