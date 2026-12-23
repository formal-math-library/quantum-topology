import Canon.Bridge.Proofs.PrTensor.Central
import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.BraidedCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CenterTransport
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# The centred collage of a central algebra

The two restrictions of the central functor of a central algebra pass to the codes: decode, apply
the restriction, push to the Drinfeld centre of the code. So the code of the algebra, as a collage
on a point, is centred over the codes of the two braided tensor categories.

## Main definitions

* `BraidedDualizability.BrTensModel.centralSystemOfCenter`: a functor to the centre as a central
  system on a point.
* `BraidedDualizability.BrTensModel.codedLeft`, `BraidedDualizability.BrTensModel.codedLeftCross`,
  and the same on the right: the coded central functors and their crossings.
* `BraidedDualizability.BrTensModel.centralCollage`: the centred collage of a central algebra.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

section OfCenter

variable (P : PrCode k) [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (G : A ⥤ Center P.Obj) [G.Monoidal]
  (hG : IsCocontinuousLinear k (G ⋙ Center.forget P.Obj))
  (hbr : ∀ a a' : A, μ G a a' ≫ G.map (br a a').hom =
    (β_ (G.obj a) (G.obj a')).hom ≫ μ G a' a)

/-- A monoidal functor to the Drinfeld centre of a coded tensor category that carries `br` to the
braiding is a central system on the collage on a point. -/
def centralSystemOfCenter : CentralSystem (Collage.point P) A br where
  obj _ := G ⋙ Center.forget P.Obj
  cocontinuous _ := hG
  μ _ a a' := (Center.forget P.Obj).mapIso (Functor.Monoidal.μIso G a a')
  ε _ := (Center.forget P.Obj).mapIso (Functor.Monoidal.εIso G)
  μ_naturality_left _ _ _ f a' := congrArg Center.Hom.f (μ_natural_left G f a')
  μ_naturality_right _ a _ _ f := congrArg Center.Hom.f (μ_natural_right G a f)
  μ_assoc _ a a' a'' := congrArg Center.Hom.f (Functor.LaxMonoidal.associativity G a a' a'')
  μ_lu _ a := (congrArg Center.Hom.f (Functor.LaxMonoidal.left_unitality G a)).symm
  μ_ru _ a := (congrArg Center.Hom.f (Functor.LaxMonoidal.right_unitality G a)).symm
  cross _ a X := (G.obj a).2.β X
  cross_naturality_left _ _ _ f X := (G.map f).comm X
  cross_naturality_right _ a _ _ f := (G.obj a).2.naturality f
  cross_comp _ _ a X Y := (G.obj a).2.monoidal X Y
  cross_tensor _ a a' X := ((μ G a a').comm X).trans (by
    change ((α_ _ _ _).hom ≫ _ ◁ _ ≫ (α_ _ _ _).inv ≫ _ ▷ _ ≫ (α_ _ _ _).hom) ≫ _ ◁ _ = _
    simp only [Category.assoc]
    rfl)
  cross_braiding _ a a' := (congrArg Center.Hom.f (hbr a a')).symm

end OfCenter

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B)

/-- The category of the code of the tensor category of a central algebra. -/
abbrev AlgCode : Type (u + 1) := (TensorCat.code (tens C.toTensCat)).Obj

/-- Decoding to the tensor category of a central algebra. -/
abbrev algDecode : AlgCode C ⥤ C.carrier := TensorCat.decode (tens C.toTensCat)

/-- Encoding of the tensor category of a central algebra. -/
abbrev algEncode : C.carrier ⥤ AlgCode C := TensorCat.encode (tens C.toTensCat)

/-- Decoding is monoidal. -/
instance algDecodeMonoidal : (algDecode C).Monoidal := decodeMonoidal _

/-- Encoding is monoidal. -/
instance algEncodeMonoidal : (algEncode C).Monoidal := encodeMonoidal _

/-- Decoding is an equivalence. -/
instance algDecode_isEquivalence : (algDecode C).IsEquivalence :=
  (TensorCat.codeEquivalence (tens C.toTensCat)).isEquivalence_functor

/-- The comparison of encoding and decoding with the identity. -/
abbrev algEncodeDecodeIso : algEncode C ⋙ algDecode C ≅ 𝟭 C.carrier :=
  TensorCat.encodeDecodeIso (tens C.toTensCat)

instance : NatTrans.IsMonoidal (algEncodeDecodeIso C).hom := encodeDecodeIso_isMonoidal _

/-- Objects with half-braidings, pushed to the code. -/
abbrev algPush : Center C.carrier ⥤ Center (AlgCode C) :=
  centerPush (algDecode C) (algEncode C) (algEncodeDecodeIso C)

/-- The coded restriction to the first category, in the centre of the code. -/
abbrev codedLeftCenter : BrCode A ⥤ Center (AlgCode C) :=
  brDecode A ⋙ C.left ⋙ algPush C

/-- The coded restriction to the second category, in the centre of the code. -/
abbrev codedRightCenter : BrCode B ⥤ Center (AlgCode C) :=
  brDecode B ⋙ (C.right : B.carrier ⥤ Center C.carrier) ⋙ algPush C

/-- The restriction to the second category, monoidal for the category itself. -/
instance rightMonoidal : Functor.Monoidal (C.right : B.carrier ⥤ Center C.carrier) :=
  (inferInstance : C.right.Monoidal)

/-- The coded restriction to the first category is braided. -/
instance codedLeftCenterBraided : (codedLeftCenter C).Braided :=
  letI := leftBraided C
  inferInstance

/-- The coded restriction to the second category is monoidal. -/
instance codedRightCenterMonoidal : (codedRightCenter C).Monoidal :=
  inferInstanceAs (brDecode B ⋙ (C.right : B.carrier ⥤ Center C.carrier) ⋙ algPush C).Monoidal

/-- The coded functor of a central algebra on its first category. -/
abbrev codedLeft : BrCode A ⥤ AlgCode C := codedLeftCenter C ⋙ Center.forget (AlgCode C)

/-- The coded functor of a central algebra on its second category. -/
abbrev codedRight : BrCode B ⥤ AlgCode C := codedRightCenter C ⋙ Center.forget (AlgCode C)

/-- The crossing of the coded functor on the first category. -/
abbrev codedLeftCross (a : BrCode A) (X : AlgCode C) :
    (codedLeft C).obj a ⊗ X ≅ X ⊗ (codedLeft C).obj a :=
  ((codedLeftCenter C).obj a).2.β X

/-- The crossing of the coded functor on the second category. -/
abbrev codedRightCross (b : BrCode B) (X : AlgCode C) :
    (codedRight C).obj b ⊗ X ≅ X ⊗ (codedRight C).obj b :=
  ((codedRightCenter C).obj b).2.β X

/-- The coded functor on the second category carries the inverse braiding to the braiding. -/
theorem codedRight_braided (b b' : BrCode B) :
    μ (codedRightCenter C) b b' ≫ (codedRightCenter C).map (β_ b' b).inv =
      (β_ ((codedRightCenter C).obj b) ((codedRightCenter C).obj b')).hom ≫
        μ (codedRightCenter C) b' b := by
  let : BraidedCategory B.carrier := B.braided
  let G : B.carrier ⥤ Center (AlgCode C) := (C.right : B.carrier ⥤ Center C.carrier) ⋙ algPush C
  have hd : μ (brDecode B) b b' ≫ (brDecode B).map (β_ b' b).inv =
      (β_ ((brDecode B).obj b') ((brDecode B).obj b)).inv ≫ μ (brDecode B) b' b := by
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have h := right_braided C ((brDecode B).obj b) ((brDecode B).obj b')
  change (μ G _ _ ≫ G.map (μ (brDecode B) b b')) ≫ G.map ((brDecode B).map (β_ b' b).inv) =
    _ ≫ μ G _ _ ≫ G.map (μ (brDecode B) b' b)
  rw [Category.assoc, ← G.map_comp, hd, G.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  change (μ (algPush C) _ _ ≫ (algPush C).map (μ C.right _ _)) ≫
      (algPush C).map (C.right.map (B.braided.braiding _ _).inv) =
    _ ≫ μ (algPush C) _ _ ≫ (algPush C).map (μ C.right _ _)
  rw [Category.assoc, ← (algPush C).map_comp, h, (algPush C).map_comp,
    reassoc_of% (Functor.LaxBraided.braided (F := algPush C) _ _)]
  rfl

/-- The coded functor on the first category is linear and cocontinuous. -/
theorem isCocontinuousLinear_codedLeft : IsCocontinuousLinear k (codedLeft C) :=
  have h : IsCocontinuousLinear k (C.left ⋙ Center.forget C.carrier) :=
    ⟨(left_cocontinuous C).1, (left_cocontinuous C).2.1, (left_cocontinuous C).2.2⟩
  ((TensorCat.isCocontinuousLinear_decode (tens A.toTensCat)).comp h).comp
    (TensorCat.isCocontinuousLinear_encode (tens C.toTensCat))

/-- The coded functor on the second category is linear and cocontinuous. -/
theorem isCocontinuousLinear_codedRight : IsCocontinuousLinear k (codedRight C) :=
  have h : IsCocontinuousLinear k
      ((C.right : B.carrier ⥤ Center C.carrier) ⋙ Center.forget C.carrier) :=
    ⟨(right_cocontinuous C).1, (right_cocontinuous C).2.1, (right_cocontinuous C).2.2⟩
  ((TensorCat.isCocontinuousLinear_decode (tens B.toTensCat)).comp h).comp
    (TensorCat.isCocontinuousLinear_encode (tens C.toTensCat))

/-- The images of the two categories centralize each other. -/
theorem codedCentralize (a : BrCode A) (b : BrCode B) :
    (β_ ((codedLeftCenter C).obj a) ((codedRightCenter C).obj b)).hom ≫
        (β_ ((codedRightCenter C).obj b) ((codedLeftCenter C).obj a)).hom = 𝟙 _ := by
  have h := PrTensorLemmas.centralize_sectL_sectR C.isProdBraided ((brDecode A).obj a)
    ((brDecode B).obj b)
  let P := algPush C
  let x := C.left.obj ((brDecode A).obj a)
  let y := C.right.obj ((brDecode B).obj b)
  change (β_ (P.obj x) (P.obj y)).hom ≫ (β_ (P.obj y) (P.obj x)).hom = 𝟙 _
  have h' : (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _ := h
  rw [← cancel_mono (μ P x y), Category.assoc, Category.id_comp,
    ← Functor.LaxBraided.braided (F := P) y x,
    ← reassoc_of% (Functor.LaxBraided.braided (F := P) x y), ← P.map_comp, h', P.map_id,
    Category.comp_id]

/-- The central system of the first category on the code of a central algebra. -/
def leftSystem : CentralSystem (TensorCat.collage (tens C.toTensCat)) (BrCode A)
    (fun a a' ↦ β_ a a') :=
  centralSystemOfCenter _ (codedLeftCenter C) (isCocontinuousLinear_codedLeft C)
    fun _ _ ↦ Functor.LaxBraided.braided _ _

/-- The central system of the second category on the code of a central algebra. -/
def rightSystem : CentralSystem (TensorCat.collage (tens C.toTensCat)) (BrCode B)
    (fun b b' ↦ (β_ b' b).symm) :=
  centralSystemOfCenter _ (codedRightCenter C) (isCocontinuousLinear_codedRight C)
    (codedRight_braided C)

/-- The centred collage on a point of a central algebra. -/
def centralCollage : CentredCollage k (Fin 1) (BrCode A) (BrCode B) where
  collage := TensorCat.collage (tens C.toTensCat)
  left := leftSystem C
  right := rightSystem C
  centralize _ a b := congrArg Center.Hom.f (codedCentralize C a b)

end BraidedDualizability.BrTensModel
