/-
A tensor category as a central algebra over the vector spaces on both sides.
-/
import Canon.Lemmas.Links3.TensorCat.UnitFunctor
import Canon.PrTensor.Central

/-!
# Tensor categories as endomorphisms of the category of vector spaces

The category of vector spaces is the unit object of the Morita theory of braided tensor categories.
Its 1-endomorphisms are the tensor categories: a tensor category `C` has exactly one central
structure over the vector spaces on both sides, up to isomorphism.

## Main definitions

* `Published3.TensorCat.vectAlgebra C`: the central algebra of a tensor category `C`.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory PrTensor
open _root_.TensorCat (DrinfeldCenter)

variable {k : Type u} [Field k]

/-- A tensor category `C` in the presentable setting as a **central algebra over the vector spaces**
on both sides, a 1-endomorphism of the category of vector spaces in the Morita theory of braided
tensor categories. The central functor sends the vector spaces `V` and `W` to the sum
`(V ⊗ W) ⊗ 𝟙` of copies of the unit object of the Drinfeld centre of `C`.

See more: brochier-jordan-snyder-dualizability p.34
See more: brochier-jordan-snyder-dualizability p.35 -/
noncomputable def vectAlgebra (C : TensCat k) :
    CentralAlg (BrTensCat.vect k) (BrTensCat.vect k) where
  toTensCat := C
  functor := tensor (ModuleCat.{u} k) ⋙ unitFunctor k (DrinfeldCenter C.carrier)
  monoidal := inferInstanceAs
    (tensor (ModuleCat.{u} k) ⋙ unitFunctor k (DrinfeldCenter C.carrier)).Monoidal
  isProdBraided := isProdBraided_tensor_comp_unitFunctor k (DrinfeldCenter C.carrier)
  isCocontinuousBilinear := isCocontinuousBilinear_tensor_comp_unitFunctor C

end Published3.TensorCat
