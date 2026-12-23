/-
Tests for the central algebra of a tensor category over the vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FreeTest.Universal
import Canon.Lemmas.BraidedDualizability.ZeroProducts
import Canon.Lemmas.Links3.TensorCat.VectAlgebra
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Published3.TensorCat.VectAlgebra

/-!
# Tests for the central algebra of a tensor category

* A tensor category has exactly one structure of central algebra over the vector spaces on both
  sides.
* The central functor sends two vector spaces with bases to the sum of copies of the unit object
  indexed by the pairs of basis vectors.
* The representations of a group and the vector spaces themselves are central algebras of this kind;
  the second one is the identity 1-morphism of the category of vector spaces.
* The algebra has the tensor product of the tensor category, in the same order.
* The algebra of the zero tensor category is zero.
-/

namespace Published3.TensorCat.VectAlgebraSanity

open CategoryTheory Limits MonoidalCategory PrTensor
open _root_.TensorCat (DrinfeldCenter)

universe u

section

variable {k : Type u} [Field k]

/-- Property. The central functor of every central algebra over the vector spaces on both sides is
the one given here, up to a monoidal isomorphism. -/
theorem exists_functor_iso (D : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)) :
    ∃ e : D.functor ≅ tensor (ModuleCat.{u} k) ⋙ unitFunctor k (DrinfeldCenter D.carrier),
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom D.monoidal.toLaxMonoidal
        (vectAlgebra D.toTensCat).monoidal.toLaxMonoidal :=
  exists_monoidal_natIso_vectAlgebra D

/-- Value. The central functor sends two vector spaces with bases to the sum of copies of the unit
object indexed by the pairs of basis vectors. -/
theorem nonempty_functor_obj_iso (C : TensCat k) {ι κ : Type u} {V W : ModuleCat.{u} k}
    (b : Module.Basis ι k V) (c : Module.Basis κ k W) :
    Nonempty (((vectAlgebra C).functor.obj (V, W)).1 ≅ ∐ fun _ : ι × κ => 𝟙_ C.carrier) := by
  obtain ⟨e, -⟩ := exists_monoidal_natIso_unitFunctor C
  obtain ⟨i⟩ := nonempty_leftAdjoint_obj_iso k (unitFunctorAdjunction k C.carrier)
    (V := V ⊗ W) (b.tensorProduct c)
  exact ⟨e.app (V ⊗ W) ≪≫ i⟩

/-- Example. The central algebra of the category of vector spaces is its identity 1-morphism: it has
the central functor of the regular central algebra. -/
theorem exists_regular_iso :
    ∃ e : (CentralAlg.Regular.canonical (BrTensCat.vect k)).functor ≅
        (vectAlgebra (BrTensCat.vect k).toTensCat).functor,
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
        (CentralAlg.Regular.canonical (BrTensCat.vect k)).monoidal.toLaxMonoidal
        (vectAlgebra (BrTensCat.vect k).toTensCat).monoidal.toLaxMonoidal :=
  exists_functor_iso (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg

/-- Example. In the central algebra of the representations of a group two vector spaces go to their
tensor product with the trivial action. -/
theorem exists_representation_iso (G : Type) [Group G] :
    Nonempty (PrTensorLemmas.trivRegularFunctor k G ≅
      (vectAlgebra (PrTensorLemmas.repBrTensCat k G).toTensCat).functor) :=
  have ⟨e, _⟩ := exists_functor_iso (PrTensorLemmas.repVectCentralAlg k G)
  ⟨e⟩

end

section Closed

open BraidedDualizability.FreeTest PrTensorLemmas

attribute [local instance] preservesColimits_curriedTensor_left
  preservesColimits_curriedTensor_right gradedObjectPreadditive gradedObjectLinear
  wordDecidableEq gradedMonoidal

/-- Value. In the central algebra of the vector spaces graded by words the product of the lines of
two letters is the line of the word with these letters in the same order. -/
theorem vectAlgebra_word :
    Nonempty (MonoidalCategoryStruct.tensorObj
      (C := (vectAlgebra (gradedTens ℚ (FreeAddMonoid Bool))).carrier)
      (gradedUnitAt ℚ (FreeAddMonoid Bool) (FreeAddMonoid.of false))
      (gradedUnitAt ℚ (FreeAddMonoid Bool) (FreeAddMonoid.of true)) ≅
        gradedUnitAt ℚ (FreeAddMonoid Bool) (FreeAddMonoid.of false + FreeAddMonoid.of true)) := by
  have h := isIso_gradedUnitDesc_tensor (k := ℚ) (FreeAddMonoid.of false) (FreeAddMonoid.of true)
  exact ⟨(@asIso _ _ _ _ _ h).symm⟩

/-- Degenerate case. The central algebra of the zero tensor category is zero. -/
theorem vectAlgebra_zero (X : (vectAlgebra (zeroTensCat.{0} ℚ)).carrier) : IsZero X :=
  BraidedDualizability.isZero_zeroTensCat X

end Closed

end Published3.TensorCat.VectAlgebraSanity
