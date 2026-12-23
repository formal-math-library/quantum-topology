import Canon.Published3.Hopf.ModuleTensor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tests for the tensor product of modules over a bialgebra

The dimension of the tensor product, the action on it and the maps on pure tensors.  Group-like
elements act on both factors at once, skew-primitive elements by a twisted product rule.
-/

namespace Published3.ModuleTensorSanity

universe u

open CategoryTheory
open scoped TensorProduct ModuleCat

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {N N' M M' : ModuleCat.{u} H}

/-- The dimension of `N ⊗ M` is the product of the dimensions. -/
theorem finrank_obj_obj :
    Module.finrank k (((moduleTensoringRight k H).obj M).obj N) =
      Module.finrank k N * Module.finrank k M := by
  rw [← Module.finrank_tensorProduct]
  refine LinearEquiv.finrank_eq { AddEquiv.refl (N ⊗[k] M) with map_smul' := fun r x => ?_ }
  exact LinearMap.congr_fun (Bialgebra.tensorRep_algebraMap N M r) x

/-- The pure tensor `n ⊗ m` as an element of the module `N ⊗ M`. -/
def tmul (n : N) (m : M) : ((moduleTensoringRight k H).obj M).obj N :=
  (n ⊗ₜ[k] m : N ⊗[k] M)

/-- The map `f ⊗ id`. -/
theorem map_tmul (f : N ⟶ N') (n : N) (m : M) :
    ((moduleTensoringRight k H).obj M).map f (tmul n m) = tmul (f n) m :=
  rfl

/-- The map `id ⊗ g`. -/
theorem map_app_tmul (g : M ⟶ M') (n : N) (m : M) :
    ((moduleTensoringRight k H).map g).app N (tmul n m) = tmul n (g m) :=
  rfl

/-- The bialgebra acts through its comultiplication. -/
theorem smul_eq_tensorRep (a : H) (x : N ⊗[k] M) :
    a • (show ((moduleTensoringRight k H).obj M).obj N from x) =
      (Hopf.tensorRep (Algebra.lsmul k k N) (Algebra.lsmul k k M) a x : N ⊗[k] M) :=
  rfl

/-- A group-like element acts on both factors. -/
theorem smul_tmul_of_groupLike {a : H} (ha : Coalgebra.comul (R := k) a = a ⊗ₜ a) (n : N) (m : M) :
    a • tmul (k := k) n m = tmul (a • n) (a • m) := by
  refine (smul_eq_tensorRep a (n ⊗ₜ[k] m)).trans ?_
  simp only [Hopf.tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ha,
    Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- An element `a` with `Δ a = a ⊗ g + b ⊗ a` acts by a twisted product rule, in which `g` acts on
the second factor and `b` on the first. -/
theorem smul_tmul_of_skewPrimitive {a b g : H}
    (ha : Coalgebra.comul (R := k) a = a ⊗ₜ g + b ⊗ₜ a) (n : N) (m : M) :
    a • tmul (k := k) n m = tmul (a • n) (g • m) + tmul (b • n) (a • m) := by
  refine (smul_eq_tensorRep a (n ⊗ₜ[k] m)).trans ?_
  simp only [Hopf.tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ha, map_add,
    Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

end Published3.ModuleTensorSanity
