import Canon.CategoryTheory.Monoidal.Braided.Reverse

noncomputable section

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Braided.Reverse

/-- The braided monoidal equivalence `sVec ≃ sVec^rev` over `ℚ`: the identity functor, braided
because the Koszul braiding of `sVec` is symmetric (`c_{Y,X} ∘ c_{X,Y} = 1`), so it agrees with
the reverse braiding `c̄_{X,Y} = c_{Y,X}⁻¹`. See more: EGNO, Tensor categories, §8.1. -/
def superVectReverse :
    @BraidedEquivalence (SuperVect ℚ) _ _ _ (SuperVect ℚ) _ _ (reverseBraiding (SuperVect ℚ)) :=
  @BraidedEquivalence.mk (SuperVect ℚ) _ _ _ (SuperVect ℚ) _ _ (reverseBraiding (SuperVect ℚ))
    (𝟭 (SuperVect ℚ)) (SymmetricCategory.equivReverseBraiding (SuperVect ℚ)) inferInstance

end QT.Witnesses.CategoryTheory.Monoidal.Braided.Reverse

