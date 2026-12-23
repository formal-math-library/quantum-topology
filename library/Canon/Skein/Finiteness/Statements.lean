/-
Finite-dimensionality of the Kauffman bracket skein module of a closed oriented 3-manifold.
-/
import Canon.Skein.Module
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Finiteness of skein modules

The theorem of Gunningham, Jordan and Safronov, conjectured by Witten: for a closed oriented
3-manifold, the skein module defined by the Kauffman bracket, with coefficients in the field
`ℚ(A)`, has finite dimension.
-/

open scoped Manifold ContDiff

namespace Skein

/-- **Finiteness of skein modules** (Gunningham–Jordan–Safronov, Theorem 1 and Corollary 4.9).
Let `M` be a closed oriented 3-manifold: a compact Hausdorff smooth manifold without boundary,
modelled on a real vector space of dimension three, with an orientation `o`.  Take for
coefficients the field `ℚ(A)` of rational functions in one variable over `ℚ`, and for the
parameter of the Kauffman bracket the variable `A` itself, a unit of `ℚ(A)`.  Then the skein
module of `M` with these coefficients is a finite-dimensional vector space over `ℚ(A)`.

Catalogue: qt-thm-finiteness-of-skein-modules-witten-s-finiteness-conjecture
First proved or stated (we believe): Gunningham, Jordan, Safronov (2023), The finiteness conjecture for skein modules [completed skein modules]; Belletti, Detcherry (2025) [generic finiteness]; Jordan, Romaidis (2025), arXiv:2509.22313 [generic finiteness]. -/
theorem finiteDimensional_skeinModule_ratFunc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) :
    FiniteDimensional (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) :=
  sorry

end Skein
