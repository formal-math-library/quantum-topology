import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.DecodedCrossing

/-!
# The coded restrictions of a central functor, decoded

Decoded, the coded restrictions of the central functor of a central algebra are its restrictions,
monoidally, and their crossings decode to the half-braidings.

## Main definitions

* `BraidedDualizability.BrTensModel.decodedLeft`, `BraidedDualizability.BrTensModel.decodedRight`:
  the two comparisons.

## Main results

* `BraidedDualizability.BrTensModel.decodesTo_codedLeftCross`,
  `BraidedDualizability.BrTensModel.decodesTo_codedRightCross`: the crossings decode.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

/-- A pushed crossing decodes to the crossing. -/
theorem decodesTo_pushCrossing {T T' : Type*} [Category T] [MonoidalCategory T] [Category T']
    [MonoidalCategory T'] (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T')
    [E.Monoidal] (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom] (a : T) (b : ∀ u, a ⊗ u ≅ u ⊗ a)
    (m : T') :
    DecodesTo D (pushApp D E η a).hom (𝟙 _) (pushCrossing D E η a b m).hom (b (D.obj m)).hom := by
  unfold DecodesTo
  rw [id_tensorHom, tensorHom_id, map_pushCrossing]
  simp

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B)

/-- The restriction of a central functor to the first category, as a functor to the algebra. -/
abbrev leftForget : A.carrier ⥤ C.carrier := C.left ⋙ Center.forget C.carrier

/-- The restriction of a central functor to the second category, as a functor to the algebra. -/
abbrev rightForget : B.carrier ⥤ C.carrier :=
  (C.right : B.carrier ⥤ Center C.carrier) ⋙ Center.forget C.carrier

/-- A pushed object with a half-braiding decodes to the object. -/
def decodedPushIso : (algPush C ⋙ Center.forget (AlgCode C)) ⋙ algDecode C ≅
    Center.forget C.carrier :=
  NatIso.ofComponents (fun z ↦ pushApp (algDecode C) (algEncode C) (algEncodeDecodeIso C) z.1)
    fun f ↦ pushIso_naturality (algDecode C) (algEncode C) (algEncodeDecodeIso C) f.f

/-- The comparison of a pushed object with the object is monoidal. -/
instance decodedPushIso_isMonoidal : NatTrans.IsMonoidal (decodedPushIso C).hom where
  unit := by
    change (ε (algDecode C) ≫ (algDecode C).map (𝟙 _ ≫ ε (algEncode C) ≫
      (algEncode C).map (𝟙 (𝟙_ C.carrier)))) ≫ _ = 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans
      (pushIso_unit (algDecode C) (algEncode C) (algEncodeDecodeIso C))
  tensor z w := by
    change (μ (algDecode C) _ _ ≫ (algDecode C).map (𝟙 _ ≫ μ (algEncode C) z.1 w.1 ≫
      (algEncode C).map (𝟙 (z.1 ⊗ w.1)))) ≫ _ = _ ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      (pushIso_tensor (algDecode C) (algEncode C) (algEncodeDecodeIso C) z.1 w.1)).trans
        (Category.comp_id _).symm

/-- The coded restriction to the first category decodes to the restriction. -/
def decodedLeft : codedLeft C ⋙ algDecode C ≅ brDecode A ⋙ leftForget C :=
  Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (brDecode A) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft C.left ((Functor.associator _ _ _).symm ≪≫ decodedPushIso C))

/-- The decoded comparison on the first category is monoidal. -/
instance decodedLeft_isMonoidal : NatTrans.IsMonoidal (decodedLeft C).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ _ _).hom ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (brDecode A) ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft C.left ((Functor.associator _ _ _).inv ≫ (decodedPushIso C).hom))))

/-- The coded restriction to the second category decodes to the restriction. -/
def decodedRight : codedRight C ⋙ algDecode C ≅ brDecode B ⋙ rightForget C :=
  Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (brDecode B) (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (C.right : B.carrier ⥤ Center C.carrier)
        ((Functor.associator _ _ _).symm ≪≫ decodedPushIso C))

/-- The decoded comparison on the second category is monoidal. -/
instance decodedRight_isMonoidal : NatTrans.IsMonoidal (decodedRight C).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ _ _).hom ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (brDecode B) ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (C.right : B.carrier ⥤ Center C.carrier)
          ((Functor.associator _ _ _).inv ≫ (decodedPushIso C).hom))))

/-- The decoded comparison on the first category is the comparison of a pushed object. -/
theorem decodedLeft_hom_app (a : BrCode A) : (decodedLeft C).hom.app a =
    (pushApp (algDecode C) (algEncode C) (algEncodeDecodeIso C)
      (C.left.obj ((brDecode A).obj a)).1).hom := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ = _
  simp only [Category.id_comp]
  rfl

/-- The decoded comparison on the second category is the comparison of a pushed object. -/
theorem decodedRight_hom_app (b : BrCode B) : (decodedRight C).hom.app b =
    (pushApp (algDecode C) (algEncode C) (algEncodeDecodeIso C)
      (C.right.obj ((brDecode B).obj b)).1).hom := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ = _
  simp only [Category.id_comp]
  rfl

/-- The crossing on the first category decodes to the half-braiding. -/
theorem decodesTo_codedLeftCross (a : BrCode A) (X : AlgCode C) :
    DecodesTo (algDecode C) ((decodedLeft C).hom.app a) (𝟙 _) (codedLeftCross C a X).hom
      ((C.left.obj ((brDecode A).obj a)).2.β ((algDecode C).obj X)).hom := by
  rw [decodedLeft_hom_app]
  exact decodesTo_pushCrossing _ _ _ _ _ _

/-- The crossing on the second category decodes to the half-braiding. -/
theorem decodesTo_codedRightCross (b : BrCode B) (X : AlgCode C) :
    DecodesTo (algDecode C) ((decodedRight C).hom.app b) (𝟙 _) (codedRightCross C b X).hom
      ((C.right.obj ((brDecode B).obj b)).2.β ((algDecode C).obj X)).hom := by
  rw [decodedRight_hom_app]
  exact decodesTo_pushCrossing _ _ _ _ _ _

end BraidedDualizability.BrTensModel

end
