/-
Dimension bounds for the Kauffman bracket skein module of a closed 3-manifold whose skein module
over the Laurent polynomial ring is tame.
-/
import Canon.CharacterVariety.CharRing
import Canon.Skein.Module
import Canon.Skein.Tame
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tame skein modules and the character scheme

The theorem of Detcherry, Kalfagianni and Sikora comparing the dimension of the Kauffman bracket
skein module `S(M, ℚ(A))` of a closed 3-manifold `M` with the size of the `SL₂(ℂ)`-character
scheme of `π₁(M)`, under the hypothesis that the skein module `S(M, ℚ[A, A⁻¹])` is tame.

The coordinate ring of the character scheme is `CharacterVariety.CharRing ℂ (FundamentalGroup M x)`,
and the points of the underlying algebraic set are the `ℂ`-algebra homomorphisms from this ring
to `ℂ`.  Dimensions and numbers of points are taken in `ℕ∞`.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

/-- **Dimension bounds for tame skein modules** (Detcherry–Kalfagianni–Sikora, Theorem 3.1).
Let `M` be a closed connected oriented 3-manifold: a compact connected Hausdorff smooth manifold
without boundary, modelled on a real vector space of dimension three, with an orientation `o`;
let `x` be a base point.  Write `S` for the Kauffman bracket skein module of `M` over
`ℚ[A, A⁻¹]` at the unit `A`, write `S(M)` for the one over the field `ℚ(A)` at `A`, and `B` for
the coordinate ring of the `SL₂(ℂ)`-character scheme of `π₁(M, x)`.  Assume that `S` is tame.
Then:

* the number of `ℂ`-algebra homomorphisms `B → ℂ`, that is, of points of the character scheme, is
  at most `dim_{ℚ(A)} S(M)`, which is at most `dim_ℂ B`;
* the dimension over `ℚ` of the submodule of `S` of elements killed by `A + 1` is at most the
  dimension over `ℂ` of the nilradical of `B`;
* if `B` is reduced, then `dim_{ℚ(A)} S(M)` equals the number of points, and an element of `S`
  killed by a positive power of `A + 1` is zero.

Catalogue: qt-thm-dimension-bounds-for-tame-skein-modules-via-the-character-va
First proved or stated (we believe): Detcherry, Kalfagianni, Sikora (2023), Kauffman bracket skein modules of small 3-manifolds. -/
theorem dimension_bounds_of_isTame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M)
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ≤
        Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ∧
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
        Cardinal.toENat (Module.rank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹]
          (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ
        (nilradical (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    (IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) →
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
        ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
      ∀ (y : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) (n : ℕ), 0 < n →
        (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • y = 0 → y = 0) :=
  sorry

end Skein
