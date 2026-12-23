/-
Tests of the tensor functor of a p-DG bimodule.
-/
import Canon.Lemmas.Links3.PDG.BimoduleAlong
import Canon.Published3.PDG.BimoduleTensor

/-!
# Tests of the tensor functor of a p-DG bimodule

* For the bimodule `A` along a morphism `φ : B → A` the tensor functor is the induction along `φ`.
* Over the ground field the tensor product is that of a p-DG module and a p-complex.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published3.PDG.BimoduleTensorSanity

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The tensor functor of the bimodule `A` along `φ : B → A` is the tensor product `A ⊗_B -`. -/
theorem nonempty_tensorFunctor_along_iso (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    Nonempty ((Bimodule.along φ h).tensorFunctor ≅ inductionTensor φ) :=
  ⟨Bimodule.tensorFunctorAlongIso φ h⟩

/-- Over the ground field the tensor product is `M ⊗ V`. -/
theorem nonempty_tensor_ofMod_iso (M : Mod A) (V : Mod (ground k p δ)) :
    Nonempty ((Bimodule.ofMod M).tensor V ≅ Published3.PDG.tensor M V) :=
  ⟨(Bimodule.tensorFunctorOfModIso M).app V⟩

end Published3.PDG.BimoduleTensorSanity

end
