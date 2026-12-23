import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The twist on the coend

An automorphism of the identity functor of a monoidal category with duals, such as the twist of
a ribbon category, induces an endomorphism of the coend `∫^X X ⊗ X∨`: on each leg it acts on
the first strand.

## Main definitions

* `TensorCat.IsCoendTwist θ hF T`: `T` is the endomorphism that `θ` induces on the coend `F`,
  which `hF` says to be `∫^X X ⊗ X∨`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Let `F` be the coend `∫^X X ⊗ X∨`, with its universal dinatural family
`i_X : X ⊗ X∨ ⟶ F`. The endomorphism `T` of `F` is the one that `θ` induces:
`T ∘ i_X = i_X ∘ (θ_X ⊗ X∨)` for every object `X`. For a ribbon twist this is the operator that
Lyubashenko writes `T` and that is also written `θ_F`.

As `i` is universal there is exactly one such endomorphism, and it is invertible with the one
induced by `θ⁻¹` as its inverse.

See more: rggpr-3-dimensional-tqfts p.14
Convention: the coend is that of `X ⊗ X∨` with `X∨ = ᘁX`, so `θ` acts on the first strand where the source, using `X* ⊗ X`, has it on the second; `θ` may be any automorphism of the identity functor. -/
def IsCoendTwist (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (_hF : IsDualCoend (𝟭 C) F i) (T : F ⟶ F) : Prop :=
  ∀ X : C, i X ≫ T = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X

end TensorCat
