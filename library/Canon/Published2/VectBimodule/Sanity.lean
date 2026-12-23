import Canon.Published2.VectBimodule
import Canon.Lemmas.Links2.VectBimodule.Unique
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Tests for the bimodule functor of a linear functor

A bimodule functor is the bimodule functor of its underlying functor: there is no other choice of
structure isomorphisms. So identity functors and composites have the identity and the composite
structure isomorphisms. For the functor `X ↦ X ⊗ W` on vector spaces the structure isomorphism of
the left action is the associator, and that of the right action exchanges `V` and `W`.
-/

namespace Published2.VectBimodule.Test

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w

section General

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction (FGModuleCat.{w} k) P] [MonoidalRightAction (FGModuleCat.{w} k) P]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P]
variable
  (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
  (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
  (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
  (hPl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) P))
  (hPr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) P))

/-- The underlying functor is the given one. -/
theorem toFunctor_bimoduleFunctor (F : M ⥤ N) (hF : IsRightExactLinear k F) :
    (bimoduleFunctor hMl hMr hNl hNr F hF).toFunctor = F :=
  rfl

/-- **Uniqueness**: a bimodule functor is the bimodule functor of its underlying functor. -/
theorem bimoduleFunctor_toFunctor
    (G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M N) :
    bimoduleFunctor hMl hMr hNl hNr G.toFunctor G.isRightExactLinear = G :=
  ext_toFunctor hMl hMr rfl

/-- The identity functor becomes the identity bimodule functor. -/
theorem bimoduleFunctor_id :
    bimoduleFunctor hMl hMr hMl hMr (𝟭 M) ⟨inferInstance, inferInstance, inferInstance⟩ =
      BimoduleFunctor.id k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M :=
  ext_toFunctor hMl hMr rfl

/-- The composite of two functors becomes the composite of their bimodule functors. -/
theorem bimoduleFunctor_comp (F : M ⥤ N) (hF : IsRightExactLinear k F) (G : N ⥤ P)
    (hG : IsRightExactLinear k G) :
    bimoduleFunctor hMl hMr hPl hPr (F ⋙ G) (hF.comp hG) =
      (bimoduleFunctor hMl hMr hNl hNr F hF).comp (bimoduleFunctor hNl hNr hPl hPr G hG) :=
  ext_toFunctor hMl hMr rfl

end General

section Tensor

variable (W : FGModuleCat.{0} ℚ)

/-- The tensor product of rational vector spaces is right exact and linear. -/
theorem tensor : IsRightExactBilinear ℚ (curriedTensor (FGModuleCat.{0} ℚ)) :=
  isRightExactBilinear_curriedTensor_fgModuleCat ℚ

/-- The functor `X ↦ X ⊗ W` on rational vector spaces as a bimodule functor. -/
noncomputable def tensorWith :
    BimoduleFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} ℚ) :=
  bimoduleFunctor tensor ⟨tensor.2, tensor.1⟩ tensor ⟨tensor.2, tensor.1⟩ (tensorRight W)
    (tensor.2 W)

/-- Its structure isomorphism for the left action is the associator
`(V ⊗ X) ⊗ W ≅ V ⊗ (X ⊗ W)`. -/
theorem leftLineator_tensorWith (V X : FGModuleCat.{0} ℚ) :
    δₗ (tensorWith W).toFunctor V X = (α_ V X W).hom := by
  refine FiniteModules.eq_of_natural_of_unit
    (Φ := (curriedTensor (FGModuleCat.{0} ℚ)).flip.obj X ⋙ tensorRight W)
    (Ψ := (curriedTensor (FGModuleCat.{0} ℚ)).flip.obj (X ⊗ W))
    ((tensor.2 X).comp (tensor.2 W))
    (fun V => δₗ (tensorWith W).toFunctor V X) (fun V => (α_ V X W).hom)
    (fun f => δₗ_naturality_left (tensorWith W).toFunctor f X)
    (fun f => associator_naturality_left f X W) ?_ V
  have h : δₗ (tensorWith W).toFunctor (𝟙_ (FGModuleCat.{0} ℚ)) X ≫ (λ_ (X ⊗ W)).hom =
      (λ_ X).hom ▷ W :=
    Functor.OplaxLeftLinear.δₗ_unitality_hom (tensorWith W).toFunctor X
  exact (cancel_mono (λ_ (X ⊗ W)).hom).1
    (h.trans ((Iso.eq_inv_comp _).1 (leftUnitor_tensor_hom X W)).symm)

/-- The exchange of two factors in a braided category is natural in the first of them. -/
theorem exchange_naturality {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X W : C) {V V' : C} (f : V ⟶ V') :
    (X ◁ f) ▷ W ≫ (α_ X V' W).hom ≫ X ◁ (β_ V' W).hom ≫ (α_ X W V').inv =
      ((α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv) ≫ (X ⊗ W) ◁ f := by
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left]
  simp

/-- The exchange with the unit object is the comparison by the unit isomorphisms. -/
theorem exchange_unit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X W : C) :
    (ρ_ X).hom ▷ W =
      ((α_ X (𝟙_ C) W).hom ≫ X ◁ (β_ (𝟙_ C) W).hom ≫ (α_ X W (𝟙_ C)).inv) ≫
        (ρ_ (X ⊗ W)).hom := by
  simp

/-- Its structure isomorphism for the right action exchanges `V` and `W`. -/
theorem rightLineator_tensorWith (V X : FGModuleCat.{0} ℚ) :
    δᵣ (tensorWith W).toFunctor X V =
      (α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv := by
  refine FiniteModules.eq_of_natural_of_unit
    (Φ := (curriedTensor (FGModuleCat.{0} ℚ)).obj X ⋙ tensorRight W)
    (Ψ := (curriedTensor (FGModuleCat.{0} ℚ)).obj (X ⊗ W))
    ((tensor.1 X).comp (tensor.2 W))
    (fun V => δᵣ (tensorWith W).toFunctor X V)
    (fun V => (α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv)
    (fun f => δᵣ_naturality_right (tensorWith W).toFunctor X f)
    (fun f => exchange_naturality X W f) ?_ V
  have h : δᵣ (tensorWith W).toFunctor X (𝟙_ (FGModuleCat.{0} ℚ)) ≫ (ρ_ (X ⊗ W)).hom =
      (ρ_ X).hom ▷ W :=
    Functor.OplaxRightLinear.δᵣ_unitality_hom (tensorWith W).toFunctor X
  exact (cancel_mono (ρ_ (X ⊗ W)).hom).1 (h.trans (exchange_unit X W))

end Tensor

end Published2.VectBimodule.Test
