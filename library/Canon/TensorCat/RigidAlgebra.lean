import Canon.TensorCat.Modular
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Rigid algebras

A connected commutative algebra `A` of a category with a ribbon structure `θ` is rigid when the
counit that is the left inverse of its unit makes the multiplication a non-degenerate pairing of
`A` with itself and the dimension of `A` for `θ` is not zero.

## Main definitions

* `TensorCat.IsRigidAlgebra k θ A`: the algebra `A` is a rigid algebra.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

/-- An algebra object `A` of a braided linear category with a ribbon structure `θ` is a rigid
algebra when it is commutative, connected (`Hom(𝟙, A)` is a line), some `ε : A ⟶ 𝟙` with
`η ≫ ε = 𝟙` makes `μ ≫ ε : A ⊗ A ⟶ 𝟙` the evaluation of a duality of `A` with itself, and the
dimension of `A` for the spherical structure of `θ` is not zero. That `θ` is a ribbon structure
is part of the condition, so it never holds for another automorphism of the identity.

Convention: semisimplicity of the source's ambient category is not required: any braided linear category with right duals and a ribbon structure `θ` is admitted; in the source's setting `ε` is unique.

See more: kirillov-ostrik-ade p.10 -/
def IsRigidAlgebra (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] : Prop :=
  IsRibbon θ ∧ IsCommMonObj A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 ∧
    (∃ (ε : A ⟶ 𝟙_ C) (P : ExactPairing A A),
      η[A] ≫ ε = 𝟙 (𝟙_ C) ∧ @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε) ∧
    ribbonScalarDim k θ A ≠ 0

end TensorCat
