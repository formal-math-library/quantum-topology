import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Filling
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.DimensionBounds
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.TameFinite

/-!
# The dimension of the skein module of a filling of `T(2, 2n + 1)`

When the skein module over `ℚ[A, A⁻¹]` is finitely generated it is tame, so with every character
a shadow the dimension over `ℚ(A)` is the number of characters, the character ring being reduced.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.TwoStrandTorusKnot

open CharacterVariety Skein

variable {n : ℕ} {p q : ℤ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {x₀ : M}

/-- The dimension over `ℚ(A)` is the number of characters, given finite generation over
`ℚ[A, A⁻¹]` and functionals with every character as shadow. -/
theorem finrank_skeinModule_filling (hpq : IsCoprime p q)
    (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) (hzero : p ≠ 0) (hred : p ≠ (4 * n + 2) * q)
    (hM : IsRationalSurgery (Link.torusLink 2 (2 * n + 1)).sphereImage
      (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) M)
    [Module.Finite ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)]
    [Module.Finite (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))]
    (hsupp : ∀ N, Odd N → 3 ≤ N → ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (2 * N) ∧
      characterVariety (FundamentalGroup M x₀) ⊆ shadowSupport o A x₀ N) :
    Module.finrank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      Nat.card (characterVariety (FundamentalGroup M x₀)) := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have := pathConnectedSpace_filling hM
  have hred' := isReduced_characterRing_filling hpq hM x₀ hzero hred hfour
  have h := ((dimension_bounds_of_shadowSupport hsupp IsTame.of_finite).2.2 hred').1
  exact congrArg ENat.toNat h

end Canon.TwoStrandTorusKnot

end
