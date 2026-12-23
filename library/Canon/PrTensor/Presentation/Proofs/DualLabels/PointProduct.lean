import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Identities
import Canon.PrTensor.Presentation.Proofs.DualLabels.Labels

/-!
# The product of two points is the point of the product

* `BraidedDualizability.DualLabels.nonempty_product_point_point`: the cells.
* `BraidedDualizability.DualLabels.Labels.point_productIso`: the labels, up to the scalar of the
  product of two vector spaces.
-/

universe w' w u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k]

attribute [local instance] brBraided

/-- The product of the points of two braided tensor categories is the point of their product. -/
theorem nonempty_product_point_point {X Y P : BrTensCat k} (π : BrTensCat.Product X Y P)
    {V : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k)} :
    Nonempty (CentralAlg.Product (algBack (Objects.point X)) (algBack (Objects.point Y)) V π
      (algBack (Objects.point P))) := by
  obtain ⟨a, ha⟩ := Objects.exists_vect_iso (Objects.inFst V ⋙ Objects.scalars P)
    (Objects.scalars X ⋙ Objects.inFst π)
    ((Objects.isCocontinuousLinear_inFst V).comp (Objects.isCocontinuousLinear_scalars P))
    ((Objects.isCocontinuousLinear_scalars X).comp (Objects.isCocontinuousLinear_inFst π))
  obtain ⟨b, hb⟩ := Objects.exists_vect_iso (Objects.inSnd V ⋙ Objects.scalars P)
    (Objects.scalars Y ⋙ Objects.inSnd π)
    ((Objects.isCocontinuousLinear_inSnd V).comp (Objects.isCocontinuousLinear_scalars P))
    ((Objects.isCocontinuousLinear_scalars Y).comp (Objects.isCocontinuousLinear_inSnd π))
  exact Objects.exists_product_source V π (F := Objects.scalars X) (F' := Objects.scalars Y)
    (H := Objects.scalars P) (Objects.isCocontinuousLinear_scalars X)
    (Objects.isCocontinuousLinear_scalars Y) (Objects.isCocontinuousLinear_scalars P) a b ha hb
    (CentralStructureIso.refl _) (CentralStructureIso.refl _)

namespace Labels

variable {R : SubBrTens k} {C : Type w} [Category.{w'} C] [MonoidalCategory C] (L : Labels R C)
  (hR : HasBopCells R) {X Y W : R.Obj}

/-- Two labelled points tensored give the labelled point of the product. -/
theorem point_productIso (π : BrTensCat.Product X.1 Y.1 W.1)
    (U : BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k)) :
    (L.point hR X ⊗ₘ L.point hR Y) ≫ (L.productIso π).hom =
      (L.productIso (X := ⟨BrTensCat.vect k, R.obj_vect⟩) (Y := ⟨BrTensCat.vect k, R.obj_vect⟩)
          (Z := ⟨BrTensCat.vect k, R.obj_vect⟩) U).hom ≫ L.point hR W := by
  obtain ⟨p⟩ := nonempty_product_point_point π (V := U)
  exact L.productIso_naturality (X₁ := ⟨BrTensCat.vect k, R.obj_vect⟩)
    (X₂ := ⟨BrTensCat.vect k, R.obj_vect⟩) (X := ⟨BrTensCat.vect k, R.obj_vect⟩)
    (D := ⟨_, hR.one_of_toTensCat_eq X.2 R.obj_vect X.2 rfl⟩)
    (E := ⟨_, hR.one_of_toTensCat_eq Y.2 R.obj_vect Y.2 rfl⟩)
    (F := ⟨_, hR.one_of_toTensCat_eq W.2 R.obj_vect W.2 rfl⟩) p

end Labels

end BraidedDualizability.DualLabels
