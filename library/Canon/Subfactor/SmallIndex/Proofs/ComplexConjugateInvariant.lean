import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.Subfactor.ComplexConjugation
import Canon.Lemmas.Subfactor.TracialLatticeConjugacy
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# The standard invariant of a complex conjugate inclusion

The tracial lattice of a complex conjugate of an extremal inclusion is the conjugate lattice. So
an inclusion whose lattice is not isomorphic to its conjugate, a chiral one, has another standard
invariant than its complex conjugates.

## Main results

* `SmallIndexSubfactors.isomorphic_conjugate_of_haveIsomorphic`
* `SmallIndexSubfactors.not_haveIsomorphic_of_isComplexConjugateVia`
-/

namespace SmallIndexSubfactors

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
  {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- If an inclusion has the standard invariant of a complex conjugate of itself, its tracial
lattice is isomorphic to the conjugate lattice. -/
theorem isomorphic_conjugate_of_haveIsomorphic
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice)
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (hθ : IsComplexConjugateVia N M P Q θ)
    (h : HaveIsomorphicStandardInvariants N M P Q) : L.Isomorphic L.conjugate := by
  have hext : IsExtremal P Q :=
    (isExtremal_congr h).1 ((isExtremal_iff hL).2 ⟨_, L.isTrace_toCommutingSquareLattice⟩)
  obtain ⟨𝔅, _, _, _, _, L', -, hL', -⟩ := exists_lambdaLattice_of_isExtremal hext
  have hiso : L.Isomorphic L' := (haveIsomorphic_iff hL hL').1 h
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, hφe, hφR, -⟩ := hL
  obtain ⟨-, B', _, _, _, _, T', e', tr', hT', φ', hφ', hφe', hφR', -⟩ := hL'
  obtain ⟨ψ, hψ, hψe, hψtr⟩ := exists_realisation_conjugate φ hφ hφe
    (Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR)
  exact hiso.trans (AreConjugate.isomorphic_of_realisations
    (areConjugate_complexConjugate_of_via hθ) hT.complexConjugate ψ hψ hψe hψtr hT' φ' hφ' hφe'
    (Tower.tr_eq_of_realises_toCommutingSquareLattice hT' φ' hφR')).symm

/-- An inclusion with a chiral tracial lattice does not have the standard invariant of a complex
conjugate of itself. -/
theorem not_haveIsomorphic_of_isComplexConjugateVia
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) (hne : ¬ L.Isomorphic L.conjugate)
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (hθ : IsComplexConjugateVia N M P Q θ) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := fun h =>
  hne (isomorphic_conjugate_of_haveIsomorphic hL hθ h)

end SmallIndexSubfactors
