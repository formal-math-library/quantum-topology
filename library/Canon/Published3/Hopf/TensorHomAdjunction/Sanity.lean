/-
Tests for the adjunction of tensor products and internal homs.
-/
import Canon.Published3.Hopf.TensorHomAdjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Tests for the adjunction of tensor products and internal homs

* The values of the unit, of the counit and of the bijection of homomorphisms.
* The elements of `Hom(M, N)` given by homomorphisms `M ⟶ N`.
* For vector spaces it is Mathlib's adjunction.
-/

namespace Published3.TensorHomAdjunctionSanity

universe u

open Bialgebra CategoryTheory TensorProduct
open scoped ModuleCat

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (X M N : ModuleCat.{u} H)

/-- The counit is the evaluation of linear maps. -/
theorem counit_app_tmul (f : (moduleHom k M).obj N) (m : M) :
    (tensorHomAdjunction k M).counit.app N (tensorObjEquiv _ M (f ⊗ₜ m)) = moduleHomEquiv M N f m :=
  rfl

/-- The unit sends `x` to the linear map `m ↦ x ⊗ m`. -/
theorem unit_app_apply (x : X) (m : M) :
    moduleHomEquiv M _ ((tensorHomAdjunction k M).unit.app X x) m = tensorObjEquiv X M (x ⊗ₜ m) :=
  rfl

/-- A homomorphism out of the tensor product corresponds to a homomorphism to the internal hom. -/
theorem homEquiv_apply (φ : tensorObj k X M ⟶ N) (x : X) (m : M) :
    moduleHomEquiv M N ((tensorHomAdjunction k M).homEquiv X N φ x) m =
      φ (tensorObjEquiv X M (x ⊗ₜ m)) :=
  rfl

/-- A homomorphism `g : M ⟶ N` is a homomorphism `k ⊗ M ⟶ N`, which corresponds to the homomorphism
`k ⟶ Hom(M, N)` with value `g` at `1`. -/
theorem homEquiv_trivialTensorIso (g : M ⟶ N) (m : M) :
    moduleHomEquiv M N ((tensorHomAdjunction k M).homEquiv (trivialModule k H) N
      ((trivialTensorIso k M).hom ≫ g) ((trivialModuleEquiv k H).symm 1)) m = g m :=
  congrArg g (one_smul k m)

/-- For vector spaces it is Mathlib's adjunction, with the factors of the tensor product
exchanged. -/
theorem homEquiv_eq_curry {X M N : ModuleCat.{u} k} (φ : tensorObj k X M ⟶ N)
    (f : MonoidalCategory.tensorObj M X ⟶ N)
    (h : ∀ x m, φ (tensorObjEquiv X M (x ⊗ₜ m)) = f (m ⊗ₜ x)) (x : X) (m : M) :
    moduleHomEquiv M N ((tensorHomAdjunction k M).homEquiv X N φ x) m =
      (MonoidalClosed.curry f x).hom m :=
  h x m

end Published3.TensorHomAdjunctionSanity
