/-
The pairing of the morphism spaces `Hom(A, B)` and `Hom(A*, B*)` of a pivotal category.
-/
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Scalar

/-!
# The pairing of `Hom(A, B)` with `Hom(A*, B*)`

In a pivotal category over a field `k` in which the endomorphisms of the unit object are the
scalars, a morphism `φ : A ⟶ B` and a morphism `φ' : A* ⟶ B*` between the duals give a closed
diagram, an element of `k`.

* `TensorCat.homPairing k φ φ'`: the scalar of `𝟙 ⟶ A ⊗ A* ⟶ B ⊗ B* ⟶ 𝟙`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The pairing `(φ, φ') ∈ k` of a morphism `φ : A ⟶ B` with a morphism `φ' : A* ⟶ B*` between
the duals, in a pivotal category over a field `k`: the composite
`𝟙 ⟶ A ⊗ A* ⟶ B ⊗ B* ⟶ 𝟙` of the coevaluation of `A`, the morphism `φ ⊗ φ'` and the
evaluation of `B` given by the pivotal structure, an endomorphism of the unit object, read as
the scalar by which it acts.

Convention: the source's `C` is a spherical fusion category, where `End 𝟙 = k`; here `C` is any `k`-linear pivotal category, and the value is `0` when the composite is not a unique scalar multiple of the identity of `𝟙`. The dual `X*` is Mathlib's right dual `Xᘁ`, with coevaluation `𝟙 ⟶ X ⊗ Xᘁ`, and the evaluation `B ⊗ Bᘁ ⟶ 𝟙` is the pivotal isomorphism `B ≅ Bᘁᘁ` on the first factor followed by the evaluation of `Bᘁ`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
See more: kirillov-balsam-turaev-viro-extended-tqft p.3 -/
noncomputable def homPairing (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {A B : C}
    (φ : A ⟶ B) (φ' : (Aᘁ : C) ⟶ (Bᘁ : C)) : k :=
  endScalar k (η_ A (Aᘁ : C) ≫ (φ ⊗ₘ φ') ≫
    (PivotalCategoryB.pivotalIso B).hom ▷ (Bᘁ : C) ≫ ε_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C))

end TensorCat
