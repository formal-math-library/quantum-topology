/-
The identity monoidal bimodule of a linear braided monoidal category.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.CentralBimodule

/-!
# The identity monoidal bimodule

* `TensorCat.CentralBimodule.identity B`: a linear braided monoidal category `B` as a monoidal
  `B`–`B`-bimodule, through `(a, b) ↦ (a, c_{-,a}⁻¹) ⊗ (b, c_{b,-})` to its Drinfeld centre.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]

instance additive_ofBraided : (DrinfeldCenter.ofBraided B.carrier).Additive where
  map_add {_ _ _ _} := DrinfeldCenter.hom_ext rfl

instance linear_ofBraided : (DrinfeldCenter.ofBraided B.carrier).Linear k where
  map_smul _ _ := DrinfeldCenter.hom_ext rfl

instance additive_ofReverseBraided : (DrinfeldCenter.ofReverseBraided B.carrier).Additive where
  map_add {_ _ _ _} := DrinfeldCenter.hom_ext rfl

instance linear_ofReverseBraided : (DrinfeldCenter.ofReverseBraided B.carrier).Linear k where
  map_smul _ _ := DrinfeldCenter.hom_ext rfl

/-- The images of the two canonical functors centralize each other. -/
theorem centralize_ofReverseBraided_ofBraided (X Y : B) :
    Centralize ((DrinfeldCenter.ofReverseBraided B.carrier).obj X)
      ((DrinfeldCenter.ofBraided B.carrier).obj Y) := by
  refine Center.ext _ _ ?_
  change (β_ Y X).inv ≫ (β_ Y X).hom = 𝟙 _
  rw [Iso.inv_hom_id]

/-- The two canonical functors together are braided for the reversed braiding on the first
factor. -/
theorem isProdBraided_ofReverseBraided_prod_ofBraided :
    @IsProdBraided B _ _ (reverseBraiding B.carrier) B _ _ ‹BraidedCategory B› (DrinfeldCenter B)
      _ _ _ ((DrinfeldCenter.ofReverseBraided B.carrier).prod
        (DrinfeldCenter.ofBraided B.carrier) ⋙ tensor (DrinfeldCenter B))
      inferInstance :=
  fun X X' Y Y' => @isProdBraided_prod_comp_tensor (DrinfeldCenter B.carrier) _ _ _ B.carrier _ _
    (reverseBraiding B.carrier) B.carrier _ _ _ (DrinfeldCenter.ofReverseBraided B.carrier)
    (DrinfeldCenter.ofBraided B.carrier) (DrinfeldCenter.ofReverseBraidedBundle B.carrier).2
    inferInstance (centralize_ofReverseBraided_ofBraided B) X X' Y Y'

variable [∀ X : B, PreservesFiniteColimits (tensorLeft X)]

instance preservesFiniteColimits_tensorRight (X : B) : PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The identity monoidal `B`–`B`-bimodule: the category `B` with the functor
`(a, b) ↦ (a, c_{-,a}⁻¹) ⊗ (b, c_{b,-})` from `B × B` to its Drinfeld centre, braided for the
reversed braiding on the first factor. It is right exact in each variable as the tensor product
of `B` is.

See more: kong-zheng-center-functor-fully p.28 -/
def identity : CentralBimodule.{w, v, u} k B B where
  carrier := B
  functor := (DrinfeldCenter.ofReverseBraided B.carrier).prod
    (DrinfeldCenter.ofBraided B.carrier) ⋙ tensor (DrinfeldCenter B)
  preservesFiniteColimits_left b := by
    have : PreservesFiniteColimits ((Prod.sectL B.carrier b ⋙
        (DrinfeldCenter.ofReverseBraided B.carrier).prod (DrinfeldCenter.ofBraided B.carrier) ⋙
          tensor (DrinfeldCenter B.carrier)) ⋙ DrinfeldCenter.forget B.carrier) :=
      preservesFiniteColimits_of_natIso (F := tensorRight b)
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change f ▷ b ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 b)
          simp)
    exact DrinfeldCenter.preservesFiniteColimits_of_comp_forget _
  preservesFiniteColimits_right a := by
    have : PreservesFiniteColimits ((Prod.sectR a B.carrier ⋙
        (DrinfeldCenter.ofReverseBraided B.carrier).prod (DrinfeldCenter.ofBraided B.carrier) ⋙
          tensor (DrinfeldCenter B.carrier)) ⋙ DrinfeldCenter.forget B.carrier) :=
      preservesFiniteColimits_of_natIso (F := tensorLeft a)
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change a ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 a ⊗ₘ f)
          simp)
    exact DrinfeldCenter.preservesFiniteColimits_of_comp_forget _
  additive_left b :=
    { map_add := fun {_ _ f g} => by
        change (DrinfeldCenter.ofReverseBraided B.carrier).map (f + g) ⊗ₘ
          (DrinfeldCenter.ofBraided B.carrier).map (𝟙 b) = _
        rw [Functor.map_add, MonoidalPreadditive.add_tensor]
        rfl }
  linear_left b :=
    { map_smul := fun f r => by
        change (DrinfeldCenter.ofReverseBraided B.carrier).map (r • f) ⊗ₘ
          (DrinfeldCenter.ofBraided B.carrier).map (𝟙 b) = _
        rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, ← MonoidalCategory.tensorHom_def]
        rfl }
  additive_right a :=
    { map_add := fun {_ _ f g} => by
        change (DrinfeldCenter.ofReverseBraided B.carrier).map (𝟙 a) ⊗ₘ
          (DrinfeldCenter.ofBraided B.carrier).map (f + g) = _
        rw [Functor.map_add, MonoidalPreadditive.tensor_add]
        rfl }
  linear_right a :=
    { map_smul := fun f r => by
        change (DrinfeldCenter.ofReverseBraided B.carrier).map (𝟙 a) ⊗ₘ
          (DrinfeldCenter.ofBraided B.carrier).map (r • f) = _
        rw [Functor.map_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, ← MonoidalCategory.tensorHom_def]
        rfl }
  isProdBraided := isProdBraided_ofReverseBraided_prod_ofBraided B

end TensorCat.CentralBimodule
