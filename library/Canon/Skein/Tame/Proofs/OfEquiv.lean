import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Skein.Tame.Proofs.Assembly
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The dimension bounds from the comparison of skein modules of closed manifolds

A closed connected 3-manifold is carried to a model in `Type` charted on space, where the skein
modules of the two parts of the library are compared.

## Main results

* `Skein.dimension_bounds_of_equivOther`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

/-- The dimension bounds for tame skein modules, given linear isomorphisms of the skein modules of
the two parts of the library for closed oriented manifolds over `ℝ³`.

Route: transfer by `Skein.OtherBridge.exists_euclidean_model`, then
`Skein.dimension_bounds_of_model`. -/
theorem dimension_bounds_of_equivOther
    (equiv : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o' : Manifold.Orientation (𝓡 3) N) (R : Type) [CommRing R] (A : Rˣ),
      Nonempty (SkeinModule o' R A ≃ₗ[R] Canon.SkeinModule o'.toOther R A))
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
        (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • y = 0 → y = 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ (n := 2) hE
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := OtherBridge.exists_euclidean_model (I := I) hE o
  have : ConnectedSpace N := Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨eL⟩ := equiv N o' ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
  obtain ⟨eQ⟩ := equiv N o' (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  exact dimension_bounds_of_model N o'.toOther (Φ x)
    (MulEquiv.ofBijective (FundamentalGroup.map (Φ.toHomeomorph : C(M, N)) x)
      (FundamentalGroup.map_homeomorph_bijective Φ.toHomeomorph x))
    ((SkeinModule.mapEquiv Φ hΦ).trans eL) ((SkeinModule.mapEquiv Φ hΦ).trans eQ) h

end Skein
