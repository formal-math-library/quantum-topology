import Canon.Subfactor.StronglyAmenable
import Canon.Subfactor.StandardInvariant
import Canon.LambdaLattice.CommutingSquares
import Canon.Subfactor.Index
import Canon.VonNeumann.Hyperfinite

/-!
# Statement of Popa's classification of strongly amenable subfactors
-/

open scoped ENNReal

universe u v

namespace Subfactor

/-- **Popa's classification of strongly amenable subfactors.** Let `N ≤ M` and `P ≤ Q` be
inclusions of hyperfinite factors of type II₁, both of finite Jones index and both strongly
amenable. Then each of them has a standard invariant, a λ-lattice of commuting squares on some
star-algebra of the lowest universe, and the two inclusions are conjugate, that is, some star-isomorphism of `M` onto `Q`
carries `N` onto `P`, if and only if the standard invariant of `N ≤ M` is isomorphic, as a
λ-lattice, to the standard invariant of `P ≤ Q`: every λ-lattice of commuting squares that is a
standard invariant of the first inclusion is isomorphic to every λ-lattice of commuting squares
that is a standard invariant of the second.

Catalogue: qt-thm-popa-classification-of-strongly-amenable-subfactors
First proved or stated (we believe): Popa (1994), Classification of amenable subfactors of type II. -/
theorem exists_starAlgEquiv_iff_standardInvariant_isomorphic {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) (hNM : N ≤ M) (hPQ : P ≤ Q)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor)
    (hN' : N.IsHyperfiniteB) (hM' : M.IsHyperfiniteB) (hP' : P.IsHyperfiniteB)
    (hQ' : Q.IsHyperfiniteB) (hNMfin : VonNeumannAlgebra.jonesIndex N M < ∞)
    (hPQfin : VonNeumannAlgebra.jonesIndex P Q < ∞)
    (hNMsa : IsStronglyAmenable N M) (hPQsa : IsStronglyAmenable P Q) :
    ((∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G) ∧
        ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
          (G : CommutingSquareLattice 𝔅), IsStandardInvariant P Q G) ∧
    ((∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra,
        ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N) ↔
      ∀ (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
        (G₁ : CommutingSquareLattice 𝔄) (G₂ : CommutingSquareLattice 𝔅),
        IsStandardInvariant N M G₁ → IsStandardInvariant P Q G₂ → G₁.Isomorphic G₂) := sorry

end Subfactor
