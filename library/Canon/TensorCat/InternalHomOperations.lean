/-
The evaluation, the multiplication and the unit morphisms of internal Homs in a module category.
-/
import Canon.TensorCat.InternalHom

/-!
# Evaluation, multiplication and unit morphisms of internal Homs

Let a monoidal category `C` act on a category `M`, and let an internal Hom be given between any
two objects of `M` (`TensorCat.InternalHom`): an object `Hom(M₁, M₂)` of `C` with bijections
between the morphisms `Z ⊙ₗ M₁ ⟶ M₂` of `M` and the morphisms `Z ⟶ Hom(M₁, M₂)` of `C`, natural
in `Z`.

## Main definition

* `TensorCat.InternalHom.operations h`: the three families of morphisms that such internal Homs
  carry, as a triple: the evaluations `Hom(M₁, M₂) ⊙ₗ M₁ ⟶ M₂`, the multiplications
  `Hom(M₂, M₃) ⊗ Hom(M₁, M₂) ⟶ Hom(M₁, M₃)` and the unit morphisms `𝟙_ C ⟶ Hom(X, X)`.

For one object the last two are the multiplication and the unit of the algebra of internal
endomorphisms (`TensorCat.InternalEnd`).
-/

namespace TensorCat.InternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The *evaluation, multiplication and unit morphisms* of internal Homs.  Let the monoidal
category `C` act on the category `M`, and let `h` give an internal Hom `h M₁ M₂` from `M₁` to
`M₂` for all objects `M₁`, `M₂` of `M`: an object `(h M₁ M₂).obj` of `C`, written `Hom(M₁, M₂)`
here, with the representing bijections `(h M₁ M₂).homEquiv Z` from the morphisms
`Z ⊙ₗ M₁ ⟶ M₂` of `M` to the morphisms `Z ⟶ Hom(M₁, M₂)` of `C`, natural in `Z`.  The value is
the triple of the following families of morphisms.

* The evaluation `Hom(M₁, M₂) ⊙ₗ M₁ ⟶ M₂`, for two objects: the morphism of `M` that the
  representing bijection, taken at `Z = Hom(M₁, M₂)`, matches with the identity of `Hom(M₁, M₂)`.
* The multiplication `Hom(M₂, M₃) ⊗ Hom(M₁, M₂) ⟶ Hom(M₁, M₃)`, for three objects: the morphism
  of `C` that the representing bijection of `Hom(M₁, M₃)` matches with the composite of the
  associativity constraint
  `(Hom(M₂, M₃) ⊗ Hom(M₁, M₂)) ⊙ₗ M₁ ≅ Hom(M₂, M₃) ⊙ₗ (Hom(M₁, M₂) ⊙ₗ M₁)` of the action, the
  evaluation `Hom(M₁, M₂) ⊙ₗ M₁ ⟶ M₂` acted on by `Hom(M₂, M₃)`, and the evaluation
  `Hom(M₂, M₃) ⊙ₗ M₂ ⟶ M₃`.
* The unit morphism `𝟙_ C ⟶ Hom(X, X)`, for one object: the morphism of `C` that the
  representing bijection, taken at the unit object, matches with the unit constraint
  `𝟙_ C ⊙ₗ X ⟶ X` of the action, which is the identity of `X` seen as a morphism out of
  `𝟙_ C ⊙ₗ X`.

See more: egno-tensor-categories p.166
See more: egno-tensor-categories p.166
Convention: the internal Homs are an argument, one representing object with its bijections for every pair of objects, and their existence is not asserted; the multiplication has the internal Hom out of `M₂` as its first factor; `C` is any monoidal category acting on any category. -/
def operations (h : ∀ M₁ M₂ : M, InternalHom C M₁ M₂) :
    (∀ M₁ M₂ : M, (h M₁ M₂).obj ⊙ₗ M₁ ⟶ M₂) ×
      (∀ M₁ M₂ M₃ : M, (h M₂ M₃).obj ⊗ (h M₁ M₂).obj ⟶ (h M₁ M₃).obj) ×
        (∀ X : M, 𝟙_ C ⟶ (h X X).obj) :=
  (fun M₁ M₂ => ((h M₁ M₂).homEquiv (h M₁ M₂).obj).symm (𝟙 (h M₁ M₂).obj),
    fun M₁ M₂ M₃ => (h M₁ M₃).homEquiv ((h M₂ M₃).obj ⊗ (h M₁ M₂).obj)
      ((αₗ (h M₂ M₃).obj (h M₁ M₂).obj M₁).hom ≫
        (h M₂ M₃).obj ⊴ₗ ((h M₁ M₂).homEquiv (h M₁ M₂).obj).symm (𝟙 (h M₁ M₂).obj) ≫
          ((h M₂ M₃).homEquiv (h M₂ M₃).obj).symm (𝟙 (h M₂ M₃).obj)),
    fun X => (h X X).homEquiv (𝟙_ C) (λₗ X).hom)

end TensorCat.InternalHom
