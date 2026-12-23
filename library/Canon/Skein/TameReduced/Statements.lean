/-
The skein module of a closed 3-manifold with tame skein module and reduced character scheme.
-/
import Canon.CharacterVariety.CharRing
import Canon.Skein.Module
import Canon.Skein.Tame
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tame skein module and reduced character scheme

When `S(M, ℚ[A, A⁻¹])` is tame and the `SL₂(ℂ)`-character scheme of `π₁(M)` is reduced, the
characters are finite in number and they count the dimension of `S(M, ℚ(A))`.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

/-- **Tame skein module and reduced character scheme** (Detcherry–Kalfagianni–Sikora,
Theorem 1.1, the case of equality).  Let `(M, o)` be a closed connected oriented 3-manifold and
`x` a base point.  Suppose that the Kauffman bracket skein module of `M` over `ℚ[A, A⁻¹]` is tame
and that the coordinate ring of the `SL₂(ℂ)`-character scheme of `π₁(M, x)` has no nonzero
nilpotent.  Then the character scheme has only finitely many closed points, the algebra
homomorphisms from that ring to `ℂ`, and their number is the dimension over `ℚ(A)` of the skein
module of `M` with coefficients in `ℚ(A)`.

Catalogue: qt-thm-w-detcherrykalfagiannisikora-tame-skein-module-and
First proved or stated (we believe): Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds. -/
theorem finite_points_and_rank_eq_of_isTame_of_isReduced
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M)
    (hS : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))
    (hB : IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x))) :
    Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
      Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) : Cardinal) :=
  sorry

end Skein
