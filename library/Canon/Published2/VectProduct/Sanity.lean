/-
Tests for the category of vector spaces as the product of itself with itself.
-/
import Canon.BraidedDualizability.Product
import Canon.Published2.VectProduct

/-!
# Tests for `Published2.VectProduct`

* The product of two vector spaces is their tensor product, with the product of the dimensions, and
  likewise for linear maps and for the comparison of tensor products.
* The two presentations are left and right unit constraints of the Deligne–Kelly product.
-/

namespace Published2.VectProduct.Test

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability Functor.LaxMonoidal
open scoped TensorProduct

variable {k : Type u} [Field k]

/-- The product of two vector spaces is their tensor product. -/
theorem product_obj (V W : ModuleCat.{u} k) : (product k).functor.obj (V, W) = V ⊗ W :=
  rfl

/-- The product of two linear maps is their tensor product. -/
theorem product_map {V V' W W' : ModuleCat.{u} k} (f : V ⟶ V') (g : W ⟶ W') (v : V) (w : W) :
    ((product k).functor.map (Prod.mkHom f g) : V ⊗ W ⟶ V' ⊗ W').hom (v ⊗ₜ[k] w) =
      f.hom v ⊗ₜ[k] g.hom w :=
  rfl

/-- The tensor product of two products is the product of the tensor products. -/
theorem product_μ (V V' W W' : ModuleCat.{u} k) (v : V) (v' : V') (w : W) (w' : W') :
    ModuleCat.Hom.hom (A := (V ⊗ W) ⊗ (V' ⊗ W')) (B := (V ⊗ V') ⊗ (W ⊗ W'))
        (μ (product k).functor (V, W) (V', W')) ((v ⊗ₜ[k] w) ⊗ₜ[k] (v' ⊗ₜ[k] w')) =
      (v ⊗ₜ[k] v') ⊗ₜ[k] (w ⊗ₜ[k] w') :=
  rfl

/-- The same formula holds for the product with the reversed braiding. -/
theorem productBop_μ (V V' W W' : ModuleCat.{u} k) (v : V) (v' : V') (w : W) (w' : W') :
    ModuleCat.Hom.hom (A := (V ⊗ W) ⊗ (V' ⊗ W')) (B := (V ⊗ V') ⊗ (W ⊗ W'))
        (μ (productBop k).functor (V, W) (V', W')) ((v ⊗ₜ[k] w) ⊗ₜ[k] (v' ⊗ₜ[k] w')) =
      (v ⊗ₜ[k] v') ⊗ₜ[k] (w ⊗ₜ[k] w') :=
  rfl

/-- The dimension of the product is the product of the dimensions. -/
theorem finrank_product_obj (V W : ModuleCat.{u} k) :
    let P : ModuleCat.{u} k := (product k).functor.obj (V, W)
    Module.finrank k P = Module.finrank k V * Module.finrank k W :=
  Module.finrank_tensorProduct

/-- In a braided category the tensor product is a right and a left unit constraint. -/
theorem isUnitProduct_tensor (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] :
    IsRightUnitProduct (tensor C) ∧ IsLeftUnitProduct (tensor C) := by
  refine ⟨⟨fun X => ρ_ X, fun f => ?_, fun X Y => ?_, ?_⟩,
    ⟨fun X => λ_ X, fun f => ?_, fun X Y => ?_, ?_⟩⟩
  · exact (congrArg (· ≫ _) (tensorHom_id f _)).trans (rightUnitor_naturality f)
  · rw [rightUnitor_monoidal, ← id_tensorHom]
    rfl
  · change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
    rw [← unitors_equal, Iso.inv_hom_id]
  · exact (congrArg (· ≫ _) (id_tensorHom _ f)).trans (leftUnitor_naturality f)
  · rw [leftUnitor_monoidal, ← tensorHom_id]
    rfl
  · exact (λ_ (𝟙_ C)).inv_hom_id

/-- The product presents the category of vector spaces as a unit for the Deligne–Kelly product, on
either side. -/
theorem isUnitProduct_product :
    IsRightUnitProduct (product k).functor ∧ IsLeftUnitProduct (product k).functor :=
  isUnitProduct_tensor (ModuleCat.{u} k)

/-- The same holds for the product with the reversed braiding. -/
theorem isUnitProduct_productBop :
    IsRightUnitProduct (productBop k).functor ∧ IsLeftUnitProduct (productBop k).functor :=
  isUnitProduct_tensor (ModuleCat.{u} k)

end Published2.VectProduct.Test
