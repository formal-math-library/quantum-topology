import Canon.CategoryTheory.Linear.LinearTensor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of morphisms in the linear product of two monoidal categories

For linear monoidal categories `K` and `L` the linear product `K ⊗ L`, whose objects are pairs,
is monoidal factor by factor. This file defines the tensor product of two of its morphisms.
-/

universe w v v' u u'

namespace Published3

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {k : Type w} [Field k]

/-- The tensor product of morphisms of a linear monoidal category, as a bilinear map. -/
noncomputable def tensorHomBilin {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X₁ Y₁ X₂ Y₂ : C) :
    (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k] (X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) :=
  LinearMap.mk₂ k (fun f g => f ⊗ₘ g) (fun _ _ _ => MonoidalPreadditive.add_tensor _ _ _)
    (fun c f g => by simp [tensorHom_def]) (fun _ _ _ => MonoidalPreadditive.tensor_add _ _ _)
    (fun c f g => by simp [tensorHom_def])

namespace LinearTensor

variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of morphisms of the linear product of two linear monoidal categories: the
bilinear map with `(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`, from morphisms `X₁ ⟶ Y₁` and
`X₂ ⟶ Y₂` of pairs to morphisms between the pairs tensored factor by factor.

See more: muger-subfactors-categories-ii p.6
See more: muger-subfactors-categories-ii p.5
See more: muger-subfactors-categories-ii p.6 -/
noncomputable def tensorHom (X₁ Y₁ X₂ Y₂ : LinearTensor k K L) :
    (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k]
      ((⟨X₁.fst ⊗ X₂.fst, X₁.snd ⊗ X₂.snd⟩ : LinearTensor k K L) ⟶
        ⟨Y₁.fst ⊗ Y₂.fst, Y₁.snd ⊗ Y₂.snd⟩) :=
  TensorProduct.map₂ (tensorHomBilin X₁.fst Y₁.fst X₂.fst Y₂.fst)
    (tensorHomBilin X₁.snd Y₁.snd X₂.snd Y₂.snd)

end LinearTensor

end Published3
