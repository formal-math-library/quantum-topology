import Canon.FurtherNotions.KosakiIndex
import Canon.Subfactor.Index

/-!
# Statement: the index is multiplicative and detects equality
-/

open scoped ENNReal

namespace Subfactor

universe u

/-- **Multiplicativity of the index.** For factors of type II₁ with the Jones index, and for
factors of any type with Kosaki's index of normal faithful conditional expectations `E` of `M` onto
`N`, `F` of `P` onto `M` and their composite `E ∘ F` of `P` onto `N`: the index `[M : N]` is `1`
exactly when `N = M`, and `[P : N] = [P : M] * [M : N]` in `[0, ∞]` along `N ≤ M ≤ P`.

Convention: the Hilbert space is nonzero, since a factor acts on a nonzero space: the zero algebra on the zero space has centre `0` and no index; indices are at least `1`, so the product of extended nonnegative reals is infinite as soon as one factor is.

Catalogue: qt-lem-multiplicativity-of-the-subfactor-index
First proved or stated (we believe): Jones (1983), Index for subfactors (type II₁); Kosaki (1986), Extension of Jones' theory on index to arbitrary factors. -/
theorem index_eq_one_iff_and_index_mul (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    (∀ N M : VonNeumannAlgebra H, N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        (VonNeumannAlgebra.jonesIndex N M = 1 ↔ N = M)) ∧
      (∀ N M P : VonNeumannAlgebra H, N.IsIIOneFactor → M.IsIIOneFactor → P.IsIIOneFactor →
        N ≤ M → M ≤ P →
        VonNeumannAlgebra.jonesIndex N P =
          VonNeumannAlgebra.jonesIndex M P * VonNeumannAlgebra.jonesIndex N M) ∧
      (∀ (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
        N.IsFactorB → M.IsFactorB → N ≤ M →
        IsExpectation N M E → IsNormalOn M E → IsFaithfulOn M E →
        (FurtherNotions.kosakiIndex N M E = 1 ↔ N = M)) ∧
      ∀ (N M P : VonNeumannAlgebra H) (E F : (H →L[ℂ] H) → (H →L[ℂ] H)),
        N.IsFactorB → M.IsFactorB → P.IsFactorB → N ≤ M → M ≤ P →
        IsExpectation N M E → IsNormalOn M E → IsFaithfulOn M E →
        IsExpectation M P F → IsNormalOn P F → IsFaithfulOn P F →
        FurtherNotions.kosakiIndex N P (E ∘ F) =
          FurtherNotions.kosakiIndex M P F * FurtherNotions.kosakiIndex N M E := sorry

end Subfactor
