/-
Modular subcategories of a braided category with a twist.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.RestrictTwist
import Canon.Lemmas.TensorCat.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Modular subcategories

A full subcategory of a braided `k`-linear monoidal category `C` with duals and a twist `θ` is
given by the property `P : ObjectProperty C` of its objects.  It is a modular subcategory when
`P` holds of the unit object, is preserved by tensor products, direct sums of two objects,
retracts and duals, and the full subcategory on `P` is a modular category for the tensor
product, the braiding and the duals of `C` and the restriction `TensorCat.restrictTwist P θ`
of the twist.  The ambient category is not required to be modular.

## Main definitions

* `TensorCat.IsModularSubcategory k θ P`: `P` is a modular subcategory.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A class `P` of objects of a braided `k`-linear monoidal category `C` with duals and an
automorphism `θ` of the identity functor is a modular subcategory when it contains the unit
object and the tensor product of any two of its objects, every retract of one of its objects,
every direct sum of two of its objects and the dual of each of its objects, and the full
subcategory on `P`, with the tensor product, the braiding and the duals of `C` and the
restriction of `θ`, is a modular category over `k`.

Convention: the ambient category need not be modular; a subobject is read as a retract (the same thing in a semisimple category), and a direct sum of two objects as the point of a binary bicone that is a bilimit.

See more: muger-structure-modular-categories p.10
See more: muger-structure-modular-categories p.4
See more: rowell-wang-math-tqc p.40 -/
def IsModularSubcategory (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) : Prop :=
  ∃ (_ : P.IsMonoidal) (_ : P.IsStableUnderRetracts)
    (_ : ∀ {X Y : C} (b : BinaryBicone X Y), b.IsBilimit → P X → P Y → P b.pt)
    (h : ∀ X : C, P X → P Xᘁ),
    letI := P.rightRigidFullSubcategory h
    IsModular k (restrictTwist P θ)

end TensorCat
