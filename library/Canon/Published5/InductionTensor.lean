/-
The canonical map from the tensor product of two induced objects.
-/
import Canon.Published5.Induction

/-!
# The tensor product of two induced objects

Let a finite group `G` act on an additive monoidal category `C` by functors `T_g`. Of the summands
`T_g X ⊗ T_h Y` of the tensor product of two induced objects, those with `g = h` are the summands of
the object induced by `X ⊗ Y`. The projection to them is a morphism of equivariant objects.

## Main definitions

* `Published5.inductionTensor T X Y`: the morphism `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- The canonical morphism `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)` of equivariant objects, which makes the
induction functor lax monoidal. It is zero on `T_g X ⊗ T_h Y` for different `g` and `h`, and on
`T_g X ⊗ T_g Y` it is the isomorphism to `T_g (X ⊗ Y)` of the monoidal functor `T_g`.

See more: dgno-braided-fusion-i p.42 -/
def inductionTensor (X Y : C) : inductionObj T X ⊗ inductionObj T Y ⟶ inductionObj T (X ⊗ Y) :=
  ⟨biproduct.lift fun g => (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ
      biproduct.π (fun g => (T.F g).obj Y) g) ≫ μ (T.F g) X Y, isHom_inductionObj _ fun h g => by
    have h1 := NatTrans.IsMonoidal.tensor (τ := (T.γ h g).hom) (X := X) (Y := Y)
    change (Functor.OplaxMonoidal.δ (T.F h) _ _ ≫
      ((inductionShift T X h).hom ⊗ₘ (inductionShift T Y h).hom)) ≫ _ = _
    rw [biproduct.lift_π, biproduct.lift_π, Category.assoc, tensorHom_comp_tensorHom_assoc,
      inductionShift_π, inductionShift_π, ← tensorHom_comp_tensorHom_assoc, ← h1]
    simp⟩

end Published5

end
