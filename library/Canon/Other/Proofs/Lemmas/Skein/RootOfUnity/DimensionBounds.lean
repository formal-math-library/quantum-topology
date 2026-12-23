import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LowerBound
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.TameBounds

/-!
# Dimension bounds from shadows at roots of unity

If at some primitive root of unity of order `2 N`, for each odd `N` from `3` on, every character
is the shadow of a functional, the skein module of a closed connected three-manifold that is tame
has over `ℚ(A)` at least as many dimensions as there are characters, and the bounds of Detcherry,
Kalfagianni and Sikora follow.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein

open CharacterVariety

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {x₀ : M}

/-- For a tame skein module the characters are no more than the dimension over `ℚ(A)`, given
functionals with each of them as shadow. -/
theorem toENat_mk_characterVariety_le_of_shadowSupport
    (hsupp : ∀ N, Odd N → 3 ≤ N → ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (2 * N) ∧
      characterVariety (FundamentalGroup M x₀) ⊆ shadowSupport o A x₀ N)
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ≤
      Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hsum, N, hN, hinj⟩ := h
  rcases eq_or_ne N 1 with rfl | hN1
  · have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    have := fundamentalGroup_fg (x₀ := x₀) (M := M) (𝓡 3)
    rw [(toENat_rank_ratFunc_eq_of_forall_not_injective hE x₀ hsum hinj).1,
      toENat_rank_characterRing]
    exact le_self_add
  · have h3 : 3 ≤ N := by rcases hN with ⟨k, rfl⟩; omega
    obtain ⟨A, hA, hX⟩ := hsupp N hN h3
    obtain ⟨ι, J, ⟨e⟩⟩ := hsum
    rw [← toENat_rank_primitiveRoot_eq e (by omega) hA hinj]
    exact toENat_mk_le_toENat_rank_skeinModule hE hX

/-- The dimension bounds of Detcherry, Kalfagianni and Sikora, given functionals with every
character as shadow; the dimension over `ℚ(A)` is finite by Gunningham, Jordan and Safronov. -/
theorem dimension_bounds_of_shadowSupport
    [Module.Finite (RatFunc ℚ) (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))]
    (hsupp : ∀ N, Odd N → 3 ≤ N → ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (2 * N) ∧
      characterVariety (FundamentalGroup M x₀) ⊆ shadowSupport o A x₀ N)
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ≤
        Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ∧
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
        Cardinal.toENat (Module.rank ℂ (characterRing (FundamentalGroup M x₀)))) ∧
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ (nilradical (characterRing (FundamentalGroup M x₀)))) ∧
    (IsReduced (characterRing (FundamentalGroup M x₀)) →
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
        Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ∧
      plusOneTorsion (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = ⊥) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hX := toENat_mk_characterVariety_le_of_shadowSupport hsupp h
  have hle := toENat_rank_ratFunc_le hE x₀ h.1
  have hfin : Cardinal.toENat (Module.rank (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≠ ⊤ := by
    simp [← Module.finrank_eq_rank]
  have htor := toENat_rank_torsionBy_le hE x₀ h.1 hX hfin
  refine ⟨⟨hX, hle⟩, htor, fun hred => ?_⟩
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := fundamentalGroup_fg (x₀ := x₀) (M := M) (𝓡 3)
  have h0 : Cardinal.toENat
      (Module.rank ℂ (nilradical (characterRing (FundamentalGroup M x₀)))) = 0 := by
    rw [nilradical_eq_zero]
    simp
  rw [h0, nonpos_iff_eq_zero] at htor
  rw [toENat_rank_characterRing, h0, add_zero] at hle
  exact ⟨le_antisymm hle hX, plusOneTorsion_eq_bot_of_rank htor⟩

end Canon.Skein
