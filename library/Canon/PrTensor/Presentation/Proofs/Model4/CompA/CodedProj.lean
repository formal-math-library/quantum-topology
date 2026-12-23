import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PairBifunctor
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode

/-!
# The product of the codes in a composite of central algebras

A monoidal functor of pairs of tensor categories becomes one of their codes. For the projection of
a composite of central algebras it is a product of the collages of the three coded algebras.

## Main definitions

* `BraidedDualizability.BrTensModel.codedPair`: a monoidal functor of pairs on codes.
* `BraidedDualizability.BrTensModel.compositeProduct`: the product of collages of a composite.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

section Pair

variable {S S' U : Canon.TensorCat.{u, u, u + 1} k} (G : S.carrier × S'.carrier ⥤ U.carrier)

/-- A functor of pairs on codes. -/
abbrev codedPair : (TensorCat.code S).Obj × (TensorCat.code S').Obj ⥤ (TensorCat.code U).Obj :=
  ((TensorCat.decode S).prod (TensorCat.decode S') ⋙ G) ⋙ TensorCat.encode U

/-- The coded functor of pairs decodes to the functor. -/
def codedPairIso : codedPair G ⋙ TensorCat.decode U ≅
    (TensorCat.decode S).prod (TensorCat.decode S') ⋙ G :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (TensorCat.encodeDecodeIso U) ≪≫
    Functor.rightUnitor _

/-- The comparison of a coded monoidal functor of pairs is monoidal. -/
instance [G.Monoidal] : NatTrans.IsMonoidal (codedPairIso G).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((TensorCat.decode S).prod (TensorCat.decode S') ⋙ G)
      (TensorCat.encodeDecodeIso U).hom ≫ (Functor.rightUnitor _).hom))

/-- A monoidal functor of pairs is monoidal on codes. -/
@[instance_reducible]
def codedPairMonoidal [G.Monoidal] : (codedPair G).Monoidal :=
  inferInstance

/-- The comparison of a coded monoidal functor of pairs is monoidal, by name. -/
theorem codedPairIso_isMonoidal [G.Monoidal] : NatTrans.IsMonoidal (codedPairIso G).hom :=
  inferInstance

variable {G}

/-- A cocontinuous bilinear functor of pairs is one on codes. -/
theorem isCocontinuousBilinear_codedPair
    (hG : Canon.IsCocontinuousBilinear k (Functor.curry.obj G)) :
    Canon.IsCocontinuousBilinear k (Functor.curry.obj (codedPair G)) := by
  have h := (hG.prod_comp (TensorCat.isCocontinuousLinear_decode S)
    (TensorCat.isCocontinuousLinear_decode S')).comp k (TensorCat.isCocontinuousLinear_encode U)
  exact h.of_iso (NatIso.ofComponents (fun m ↦ NatIso.ofComponents (fun n ↦ Iso.refl _)))

end Pair

section Composite

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- The projection of a composite on codes. -/
abbrev compositeCode : (TensorCat.code (tens C.toTensCat)).Obj ×
    (TensorCat.code (tens D.toTensCat)).Obj ⥤ (TensorCat.code (tens T.toTensCat)).Obj :=
  codedPair (compositeProj c)

/-- The coded projection is monoidal. -/
instance compositeCodeMonoidal : (compositeCode c).Monoidal :=
  @codedPairMonoidal _ _ (tens C.toTensCat) (tens D.toTensCat) (tens T.toTensCat) (compositeProj c)
    c.monoidal

/-- The coded projection decodes to the projection. -/
abbrev compositeCodeIso : compositeCode c ⋙ algDecode T ≅
    (algDecode C).prod (algDecode D) ⋙ compositeProj c :=
  @codedPairIso _ _ (tens C.toTensCat) (tens D.toTensCat) (tens T.toTensCat) (compositeProj c)

/-- The comparison of the coded projection is monoidal. -/
instance compositeCodeIso_isMonoidal : NatTrans.IsMonoidal (compositeCodeIso c).hom :=
  @codedPairIso_isMonoidal _ _ (tens C.toTensCat) (tens D.toTensCat) (tens T.toTensCat)
    (compositeProj c) c.monoidal

/-- The product of the coded collages of a composite of central algebras. -/
def compositeProduct :
    CollageProduct (TensorCat.collage (tens C.toTensCat))
      (TensorCat.collage (tens D.toTensCat)) (TensorCat.collage (tens T.toTensCat)) :=
  Collage.pointProduct (compositeCode c)
    (isCocontinuousBilinear_codedPair (compositeProj_bilinear c))

end Composite

end BraidedDualizability.BrTensModel

end
