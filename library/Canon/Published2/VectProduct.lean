/-
The category of vector spaces as the Deligne–Kelly product of itself with itself.
-/
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# The product of the category of vector spaces with itself

The category `Vect` of all vector spaces over a field is the unit object for the Deligne–Kelly
product, so `Vect ⊠ Vect` is `Vect` again.  The universal functor is the tensor product
`(V, W) ↦ V ⊗ W` of vector spaces.

## Main definitions

* `Published2.VectProduct.product k`: the tensor product presents `Vect` as `Vect ⊠ Vect`, as
  braided tensor categories.
* `Published2.VectProduct.productBop k`: it also presents `Vect` as the product of `Vect` with the
  same tensor category with its braiding reversed, since the braiding of `Vect` is symmetric.
-/

universe u

namespace Published2.VectProduct

open CategoryTheory MonoidalCategory PrTensor

variable (k : Type u) [Field k]

/-- The tensor product of vector spaces carries the pairs of a braiding and an inverse braiding to
the braiding, as the braiding is symmetric. -/
private theorem tensor_map_braiding_inv (V V' W W' : ModuleCat.{u} k) :
    Functor.LaxMonoidal.μ (tensor (ModuleCat.{u} k)) (V, W) (V', W') ≫
        (tensor (ModuleCat.{u} k)).map (Prod.mkHom (β_ V V').hom (β_ W' W).inv) =
      (β_ ((tensor (ModuleCat.{u} k)).obj (V, W)) ((tensor (ModuleCat.{u} k)).obj (V', W'))).hom ≫
        Functor.LaxMonoidal.μ (tensor (ModuleCat.{u} k)) (V', W') (V, W) := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  exact TensorCat.tensor_braiding_iff.2 SymmetricCategory.symmetry V V' W W'

/-- The braided tensor category `Vect` of all vector spaces over `k` as the Deligne–Kelly product of
itself with itself: the functor `(V, W) ↦ V ⊠ W` is the tensor product `V ⊗ W` over `k`.

See more: bzbj-integrating-quantum-groups p.26
See more: brochier-jordan-snyder-dualizability p.22 -/
noncomputable def product :
    BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k) where
  functor := tensor (ModuleCat.{u} k)
  monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
  isProdBraided := (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2
    SymmetricCategory.symmetry
  isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k

/-- The braided tensor category `Vect` of all vector spaces over `k` as the Deligne–Kelly product of
itself with its braiding reverse, through the tensor product over `k`.

See more: bzbj-integrating-quantum-groups p.26
See more: brochier-jordan-snyder-dualizability p.27 -/
noncomputable def productBop :
    BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k).bop (BrTensCat.vect k) where
  functor := tensor (ModuleCat.{u} k)
  monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
  isProdBraided V V' W W' := tensor_map_braiding_inv k V V' W W'
  isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k

end Published2.VectProduct
