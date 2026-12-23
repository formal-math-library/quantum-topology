/-
Tests of the functors of a p-DG bimodule on homotopy categories.
-/
import Canon.Lemmas.CategoryTheory.QuotientAdjunction
import Canon.Lemmas.Links3.PDG.BimoduleAlong
import Canon.Published3.PDG.BimoduleHomotopy
import Canon.Published3.PDG.HomotopyTensor
import Canon.Published3.PDG.TensorHomAdjunction

/-!
# Tests of the functors of a p-DG bimodule on homotopy categories

* For the bimodule `A` along a morphism `φ : B → A` they are the restriction and `A ⊗_B -`.
* Over the ground field the tensor functor is the tensor product with p-complexes.
* The two functors are adjoint.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG.BimoduleHomotopySanity

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- For the bimodule `A` along `φ : B → A` the hom functor is the restriction along `φ`. -/
theorem nonempty_homotopyHom_along_iso (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    Nonempty ((Bimodule.along φ h).homotopyHom ≅ restrictHomotopy φ) :=
  ⟨CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (Bimodule.homFunctorAlongIso φ h) (Quotient.functor (homotopic B)))⟩

/-- For the bimodule `A` along `φ : B → A` the tensor functor is `A ⊗_B -`. -/
theorem nonempty_homotopyTensor_along_iso (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    Nonempty ((Bimodule.along φ h).homotopyTensor ≅ inductionTensorHomotopy φ) :=
  ⟨CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (Bimodule.tensorFunctorAlongIso φ h) (Quotient.functor (homotopic A)))⟩

/-- Over the ground field the tensor functor is `V ↦ M ⊗ V`. -/
theorem nonempty_homotopyTensor_ofMod_iso (M : Mod A) :
    Nonempty ((Bimodule.ofMod M).homotopyTensor ≅ homotopyTensor.obj ((toHomotopy A).obj M)) :=
  ⟨CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (Bimodule.tensorFunctorOfModIso M) (Quotient.functor (homotopic A)))⟩

/-- The tensor functor is left adjoint to the hom functor. -/
theorem nonempty_adjunction (X : Bimodule A B) : Nonempty (X.homotopyTensor ⊣ X.homotopyHom) :=
  ⟨X.adjunction.quotient (homotopic B) (homotopic A)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_tensorFunctor h))
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (X.homotopic_homFunctor h))⟩

end Published3.PDG.BimoduleHomotopySanity

end
