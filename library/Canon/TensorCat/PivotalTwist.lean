/-
The automorphism of the identity functor of a natural isomorphism to the double dual.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.DrinfeldMorphism

/-!
# The twist of a natural isomorphism to the double dual

In a braided monoidal category with duals the Drinfeld morphism `u_X : X ⟶ X**` is a natural
isomorphism. The natural isomorphisms `ψ_X : X ≅ X**` therefore correspond to the automorphisms
`θ` of the identity functor through `ψ_X = u_X ∘ θ_X`, and `TensorCat.pivotalTwist C ψ hψ` is
the automorphism `θ_X = u_X⁻¹ ∘ ψ_X` of a natural `ψ`. It is a twist exactly when `ψ` is
compatible with the tensor product, that is, a pivotal structure.

For a pivotal category `C` the family `ψ` is `PivotalCategoryB.pivotalIso`, and
`TensorCat.pivotalTwist C PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality` is
the twist of the braided pivotal category `C`. The trace of `TensorCat.Ribbon` with respect to
it is the right trace of the pivotal structure, so that statements about a braided category
with a pivotal or spherical structure can use the notions defined for a twist.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The automorphism `θ` of the identity functor that a natural isomorphism `ψ_X : X ≅ X**` of
a braided monoidal category with duals determines by `ψ_X = u_X ∘ θ_X` for every object `X`,
where `u_X : X ⟶ X**` is the Drinfeld morphism. Its component at `X` is `ψ_X` followed by the
inverse of `u_X`. The isomorphism `ψ` is given by its components and the hypothesis that they
are natural; it need not be compatible with the tensor product. When it is, so that `ψ` is a
pivotal structure, `θ` is a twist, the twist of the braided pivotal category.

See more: egno-tensor-categories p.234
Convention: duals are Mathlib's right duals (EGNO's left duals), and `C` is any braided monoidal category with such duals, where the Drinfeld morphism is invertible; the source takes a braided tensor category over a field. -/
noncomputable def pivotalTwist (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (hψ : ∀ {X Y : C} (f : X ⟶ Y),
      f ≫ (ψ Y).hom = (ψ X).hom ≫ rightAdjointMate (rightAdjointMate f)) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X => ψ X ≪≫ (asIso (drinfeldMorphism X)).symm)
    (fun {X Y} f => by
      dsimp
      rw [← Category.assoc, hψ f, Category.assoc,
        rightAdjointMate_rightAdjointMate_comp_inv_drinfeldMorphism, Category.assoc])

end TensorCat
