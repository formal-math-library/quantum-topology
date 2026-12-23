import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelGluing
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Assembly
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.Dimension
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.FillingModel
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Skein modules of Dehn fillings of the torus knots `T(2, 2n + 1)`: proof
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

open CharacterVariety Skein TwoStrandTorusKnot

/-- On a filling of `T(2, 2n + 1)` away from the slopes `0` and `4n + 2` there are finitely many
characters, as many as the dimension of the skein module over `ℚ(A)`, and their number is given
by the formula.

Route: as in the source. For Theorem 8.4, `isReduced_characterRing_filling`; for Lemmas 8.2, 8.3
and 8.6 and the count, `characterVariety_filling` through
`TorusKnotFilling.commute_or_sq_eq_neg_one` and `TorusKnotFilling.ncard_slopeCharacters`; for
Theorem 4.3, `moduleFinite_skeinModule_filling` with `IsTame.of_finite`; for Theorem 3.1,
`dimension_bounds_of_shadowSupport` with `exists_root_characterVariety_subset_shadowSupport`, in
`finrank_skeinModule_filling`. Departure: the source gets finite generation from Lê's theorem on
two-bridge knot exteriors and an element of the peripheral ideal; here the surgery is moved to a
knot on the standard torus (`exists_modelGluing`) and finite generation over every ring comes
from three solid tori about the singular fibres of the Seifert fibration and the product of the
circle and a pair of pants between them. -/
theorem torusKnot_surgery_skeinModule_finrank_proved (n : ℕ) (p q : ℤ) (_hn : 1 ≤ n)
    (hpq : IsCoprime p q) (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) (hzero : p ≠ 0)
    (hred : p ≠ (4 * n + 2) * q) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) (x₀ : M)
    (hM : IsSmoothRationalSurgery o (Link.torusLink 2 (2 * n + 1)).sphereImage p q) :
    Finite (characterVariety (FundamentalGroup M x₀)) ∧
      Module.Finite (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        Nat.card (characterVariety (FundamentalGroup M x₀)) ∧
      (Nat.card (characterVariety (FundamentalGroup M x₀)) : ℚ) =
        (|(p : ℚ) / 2 - (2 * n + 1) * q| - (if 2 ∣ p then 0 else 1) / 2) * n + 1 +
          ((|p| / 2 : ℤ) : ℚ) := by
  have hM' := hM.isRationalSurgery
  obtain ⟨σ, ψ, g⟩ := exists_modelGluing n hM
  have hfin := fun (R : Type) [CommRing R] (A : Rˣ) =>
    moduleFinite_skeinModule_filling g hzero hred R A
  have := hfin ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
  have := hfin (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have := pathConnectedSpace_filling hM'
  obtain ⟨hX, hcard⟩ := characterVariety_filling hpq hM' x₀ hzero hred hfour
  exact ⟨hX, inferInstance, finrank_skeinModule_filling hpq hfour hzero hred hM'
    fun _ hN h3 => exists_root_characterVariety_subset_shadowSupport hN h3, hcard⟩

end Canon
