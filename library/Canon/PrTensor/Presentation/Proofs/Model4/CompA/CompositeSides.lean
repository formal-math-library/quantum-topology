import Canon.Other.Proofs.Lemmas.Category.ModularExtension.LagrangianEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CodedProj
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.DecodedAlgebra
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.DecodedInclusion

/-!
# The comparisons of a composite of central algebras on codes

The comparisons of the two outer categories and of the middle one in a composite of central
algebras give monoidal isomorphisms of the coded functors, which decode to them.

## Main definitions

* `BraidedDualizability.BrTensModel.compositeCodeLeft`,
  `BraidedDualizability.BrTensModel.compositeCodeMiddle`,
  `BraidedDualizability.BrTensModel.compositeCodeRight`: the three isomorphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

section

variable {X : Type*} [Category X] [MonoidalCategory X] {R : Type*} [Category R]
  [MonoidalCategory R] {T : Type*} [Category T] [MonoidalCategory T]

/-- An isomorphism of functors after a fully faithful monoidal one, cancelled. -/
abbrev cancelDecode {F G : X ⥤ R} (D : R ⥤ T) [D.Full] [D.Faithful] (θ : F ⋙ D ≅ G ⋙ D) :
    F ≅ G :=
  Functor.fullyFaithfulCancelRight D θ

omit [MonoidalCategory X] [MonoidalCategory R] [MonoidalCategory T] in
/-- A cancelled isomorphism gives back the isomorphism. -/
theorem map_cancelDecode {F G : X ⥤ R} (D : R ⥤ T) [D.Full] [D.Faithful] (θ : F ⋙ D ≅ G ⋙ D)
    (x : X) : D.map ((cancelDecode D θ).hom.app x) = θ.hom.app x := by
  simp [cancelDecode]

/-- A cancelled monoidal isomorphism is monoidal. -/
theorem cancelDecode_isMonoidal {F G : X ⥤ R} [F.Monoidal] [G.Monoidal] (D : R ⥤ T)
    [D.Monoidal] [D.Full] [D.Faithful] (θ : F ⋙ D ≅ G ⋙ D) [NatTrans.IsMonoidal θ.hom] :
    NatTrans.IsMonoidal (cancelDecode D θ).hom := by
  have e : Functor.whiskerRight (cancelDecode D θ).hom D = θ.hom :=
    NatTrans.ext (funext fun x ↦ map_cancelDecode D θ x)
  have : NatTrans.IsMonoidal (Functor.whiskerRight (cancelDecode D θ).hom D) := by
    rw [e]
    infer_instance
  exact Canon.isMonoidal_of_whiskerRight _ D

/-- A composite of three morphisms whose last is undone. -/
theorem comp_three_cancel {K : Type*} [Category K] {a b c d : K} {f : a ⟶ b} {g : b ⟶ c}
    {v : d ⟶ c} {w : c ⟶ d} (h : w ≫ v = 𝟙 c) : (f ≫ g ≫ w) ≫ v = f ≫ g := by
  simp [h]

end

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- The comparison of the first category in a composite, for the restrictions of the central
functors. -/
abbrev compositeLeftForget : leftForget T ≅
    leftForget C ⋙ Canon.inclLeft C.carrier D.carrier ⋙ compositeProj c :=
  compositeLeftIso c

/-- It is monoidal. -/
instance compositeLeftForget_isMonoidal : NatTrans.IsMonoidal (compositeLeftForget c).hom :=
  compositeLeftIso_isMonoidal c

/-- The comparison of the last category in a composite, for the restrictions of the central
functors. -/
abbrev compositeRightForget : rightForget T ≅
    rightForget D ⋙ Canon.inclRight C.carrier D.carrier ⋙ compositeProj c :=
  compositeRightIso c

/-- It is monoidal. -/
instance compositeRightForget_isMonoidal : NatTrans.IsMonoidal (compositeRightForget c).hom :=
  compositeRightIso_isMonoidal c

/-- The comparison of the middle category in a composite, for the restrictions of the central
functors. -/
abbrev compositeMiddleForget :
    rightForget C ⋙ Canon.inclLeft C.carrier D.carrier ⋙ compositeProj c ≅
      leftForget D ⋙ Canon.inclRight C.carrier D.carrier ⋙ compositeProj c :=
  compositeMiddle c

/-- It is monoidal. -/
instance compositeMiddleForget_isMonoidal : NatTrans.IsMonoidal (compositeMiddleForget c).hom :=
  compositeMiddle_isMonoidal c

/-- The inclusion of the first coded algebra in the coded composite, decoded. -/
def decodedInclLeftBase :
    (Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T ≅
      algDecode C ⋙ Canon.inclLeft C.carrier D.carrier ⋙ compositeProj c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Canon.inclLeft (AlgCode C) (AlgCode D)) (compositeCodeIso c) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (inclLeftFunctorIso (algDecode C) (algDecode D)).symm
          (compositeProj c) ≪≫ Functor.associator _ _ _

/-- The decoded inclusion of the first coded algebra is monoidal. -/
instance decodedInclLeftBase_isMonoidal : NatTrans.IsMonoidal (decodedInclLeftBase c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (Canon.inclLeft (AlgCode C) (AlgCode D)) (compositeCodeIso c).hom ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (inclLeftFunctorIso (algDecode C) (algDecode D)).inv
          (compositeProj c) ≫ (Functor.associator _ _ _).hom))

/-- A functor of the first coded algebra included in the coded composite, decoded. -/
def decodedInclLeft {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X] [Category.{u} Y]
    [MonoidalCategory Y] (J : X ⥤ AlgCode C) [J.Monoidal] (P : X ⥤ Y) [P.Monoidal]
    (Q : Y ⥤ C.carrier) [Q.Monoidal] (i : J ⋙ algDecode C ≅ P ⋙ Q) :
    (J ⋙ Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T ≅
      P ⋙ (Q ⋙ Canon.inclLeft C.carrier D.carrier ⋙ compositeProj c) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft J (decodedInclLeftBase c) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _

/-- The decoded inclusion of the first algebra is monoidal. -/
instance decodedInclLeft_isMonoidal {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (J : X ⥤ AlgCode C) [J.Monoidal] (P : X ⥤ Y)
    [P.Monoidal] (Q : Y ⥤ C.carrier) [Q.Monoidal] (i : J ⋙ algDecode C ≅ P ⋙ Q)
    [NatTrans.IsMonoidal i.hom] : NatTrans.IsMonoidal (decodedInclLeft c J P Q i).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft J (decodedInclLeftBase c).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight i.hom _ ≫
        (Functor.associator _ _ _).hom))

/-- The component of a decoded inclusion of the first algebra. -/
theorem decodedInclLeft_hom_app {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (J : X ⥤ AlgCode C) [J.Monoidal] (P : X ⥤ Y)
    [P.Monoidal] (Q : Y ⥤ C.carrier) [Q.Monoidal] (i : J ⋙ algDecode C ≅ P ⋙ Q) (x : X) :
    (decodedInclLeft c J P Q i).hom.app x =
      (compositeCodeIso c).hom.app (J.obj x, 𝟙_ (AlgCode D)) ≫
        (compositeProj c).map (i.hom.app x ×ₘ Functor.OplaxMonoidal.η (algDecode D)) := by
  simp only [decodedInclLeft, decodedInclLeftBase, inclLeftFunctorIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_map, Functor.comp_obj, NatIso.ofComponents_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  exact congrArg (_ ≫ ·) (((compositeProj c).map_comp _ _).symm.trans
    (congrArg _ (Prod.ext (Category.id_comp _) (Category.comp_id _))))

/-- The inclusion of the second coded algebra in the coded composite, decoded. -/
def decodedInclRightBase :
    (Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T ≅
      algDecode D ⋙ Canon.inclRight C.carrier D.carrier ⋙ compositeProj c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Canon.inclRight (AlgCode C) (AlgCode D)) (compositeCodeIso c) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (inclRightFunctorIso (algDecode C) (algDecode D)).symm
          (compositeProj c) ≪≫ Functor.associator _ _ _

/-- The decoded inclusion of the second coded algebra is monoidal. -/
instance decodedInclRightBase_isMonoidal : NatTrans.IsMonoidal (decodedInclRightBase c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (Canon.inclRight (AlgCode C) (AlgCode D)) (compositeCodeIso c).hom ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (inclRightFunctorIso (algDecode C) (algDecode D)).inv
          (compositeProj c) ≫ (Functor.associator _ _ _).hom))

/-- A functor of the second coded algebra included in the coded composite, decoded. -/
def decodedInclRight {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X] [Category.{u} Y]
    [MonoidalCategory Y] (J : X ⥤ AlgCode D) [J.Monoidal] (P : X ⥤ Y) [P.Monoidal]
    (Q : Y ⥤ D.carrier) [Q.Monoidal] (i : J ⋙ algDecode D ≅ P ⋙ Q) :
    (J ⋙ Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T ≅
      P ⋙ (Q ⋙ Canon.inclRight C.carrier D.carrier ⋙ compositeProj c) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft J (decodedInclRightBase c) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _

/-- The decoded inclusion of the second algebra is monoidal. -/
instance decodedInclRight_isMonoidal {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (J : X ⥤ AlgCode D) [J.Monoidal] (P : X ⥤ Y)
    [P.Monoidal] (Q : Y ⥤ D.carrier) [Q.Monoidal] (i : J ⋙ algDecode D ≅ P ⋙ Q)
    [NatTrans.IsMonoidal i.hom] : NatTrans.IsMonoidal (decodedInclRight c J P Q i).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft J (decodedInclRightBase c).hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight i.hom _ ≫
        (Functor.associator _ _ _).hom))

/-- The component of a decoded inclusion of the second algebra. -/
theorem decodedInclRight_hom_app {X Y : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] (J : X ⥤ AlgCode D) [J.Monoidal] (P : X ⥤ Y)
    [P.Monoidal] (Q : Y ⥤ D.carrier) [Q.Monoidal] (i : J ⋙ algDecode D ≅ P ⋙ Q) (x : X) :
    (decodedInclRight c J P Q i).hom.app x =
      (compositeCodeIso c).hom.app (𝟙_ (AlgCode C), J.obj x) ≫
        (compositeProj c).map (Functor.OplaxMonoidal.η (algDecode C) ×ₘ i.hom.app x) := by
  simp only [decodedInclRight, decodedInclRightBase, inclRightFunctorIso, Iso.trans_hom,
    Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_map, Functor.comp_obj,
    Category.id_comp, Category.comp_id, Category.assoc]
  exact congrArg (_ ≫ ·) (((compositeProj c).map_comp _ _).symm.trans
    (congrArg _ (Prod.ext (Category.comp_id _) (Category.id_comp _))))

/-- The decoded comparison of the first category. -/
def decodedCodeLeft : codedLeft T ⋙ algDecode T ≅
    (codedLeft C ⋙ Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T :=
  decodedLeft T ≪≫ Functor.isoWhiskerLeft (brDecode A) (compositeLeftForget c) ≪≫
    (decodedInclLeft c _ (brDecode A) (leftForget C) (decodedLeft C)).symm

/-- The decoded comparison of the first category is monoidal. -/
instance decodedCodeLeft_isMonoidal : NatTrans.IsMonoidal (decodedCodeLeft c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((decodedLeft T).hom ≫
    Functor.whiskerLeft (brDecode A) (compositeLeftForget c).hom ≫
      (decodedInclLeft c _ (brDecode A) (leftForget C) (decodedLeft C)).inv))

/-- The decoded comparison of the last category. -/
def decodedCodeRight : codedRight T ⋙ algDecode T ≅
    (codedRight D ⋙ Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T :=
  decodedRight T ≪≫ Functor.isoWhiskerLeft (brDecode E) (compositeRightForget c) ≪≫
    (decodedInclRight c _ (brDecode E) (rightForget D) (decodedRight D)).symm

/-- The decoded comparison of the last category is monoidal. -/
instance decodedCodeRight_isMonoidal : NatTrans.IsMonoidal (decodedCodeRight c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((decodedRight T).hom ≫
    Functor.whiskerLeft (brDecode E) (compositeRightForget c).hom ≫
      (decodedInclRight c _ (brDecode E) (rightForget D) (decodedRight D)).inv))

/-- The decoded comparison of the middle category. -/
def decodedCodeMiddle :
    (codedRight C ⋙ Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T ≅
      (codedLeft D ⋙ Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c) ⋙ algDecode T :=
  decodedInclLeft c _ (brDecode B) (rightForget C) (decodedRight C) ≪≫
    Functor.isoWhiskerLeft (brDecode B) (compositeMiddleForget c) ≪≫
      (decodedInclRight c _ (brDecode B) (leftForget D) (decodedLeft D)).symm

/-- The decoded comparison of the middle category is monoidal. -/
instance decodedCodeMiddle_isMonoidal : NatTrans.IsMonoidal (decodedCodeMiddle c).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((decodedInclLeft c _ (brDecode B) (rightForget C) (decodedRight C)).hom ≫
      Functor.whiskerLeft (brDecode B) (compositeMiddleForget c).hom ≫
        (decodedInclRight c _ (brDecode B) (leftForget D) (decodedLeft D)).inv))

/-- The coded comparison of the first category in a composite. -/
def compositeCodeLeft : codedLeft T ≅
    codedLeft C ⋙ Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c :=
  cancelDecode (algDecode T) (decodedCodeLeft c)

/-- The coded comparison of the first category is monoidal. -/
instance compositeCodeLeft_isMonoidal : NatTrans.IsMonoidal (compositeCodeLeft c).hom :=
  cancelDecode_isMonoidal (algDecode T) (decodedCodeLeft c)

/-- The coded comparison of the first category decodes to that of the composite. -/
theorem decode_compositeCodeLeft (a : BrCode A) :
    (algDecode T).map ((compositeCodeLeft c).hom.app a) ≫
        (compositeCodeIso c).hom.app ((codedLeft C).obj a, 𝟙_ (AlgCode D)) ≫
          (compositeProj c).map ((decodedLeft C).hom.app a ×ₘ Functor.OplaxMonoidal.η (algDecode
            D)) =
      (decodedLeft T).hom.app a ≫ (compositeLeftForget c).hom.app ((brDecode A).obj a) := by
  rw [compositeCodeLeft, map_cancelDecode]
  refine (congrArg (_ ≫ ·)
    (decodedInclLeft_hom_app c _ (brDecode A) (leftForget C) (decodedLeft C) a).symm).trans ?_
  simp only [decodedCodeLeft, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom]
  exact comp_three_cancel (Iso.inv_hom_id_app _ _)

/-- The coded comparison of the last category in a composite. -/
def compositeCodeRight : codedRight T ≅
    codedRight D ⋙ Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c :=
  cancelDecode (algDecode T) (decodedCodeRight c)

/-- The coded comparison of the last category is monoidal. -/
instance compositeCodeRight_isMonoidal : NatTrans.IsMonoidal (compositeCodeRight c).hom :=
  cancelDecode_isMonoidal (algDecode T) (decodedCodeRight c)

/-- The coded comparison of the last category decodes to that of the composite. -/
theorem decode_compositeCodeRight (e : BrCode E) :
    (algDecode T).map ((compositeCodeRight c).hom.app e) ≫
        (compositeCodeIso c).hom.app (𝟙_ (AlgCode C), (codedRight D).obj e) ≫
          (compositeProj c).map (Functor.OplaxMonoidal.η (algDecode C) ×ₘ (decodedRight
            D).hom.app e) =
      (decodedRight T).hom.app e ≫ (compositeRightForget c).hom.app ((brDecode E).obj e) := by
  rw [compositeCodeRight, map_cancelDecode]
  refine (congrArg (_ ≫ ·)
    (decodedInclRight_hom_app c _ (brDecode E) (rightForget D) (decodedRight D) e).symm).trans ?_
  simp only [decodedCodeRight, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom]
  exact comp_three_cancel (Iso.inv_hom_id_app _ _)

/-- The coded comparison of the middle category in a composite. -/
def compositeCodeMiddle :
    codedRight C ⋙ Canon.inclLeft (AlgCode C) (AlgCode D) ⋙ compositeCode c ≅
      codedLeft D ⋙ Canon.inclRight (AlgCode C) (AlgCode D) ⋙ compositeCode c :=
  cancelDecode (algDecode T) (decodedCodeMiddle c)

/-- The coded comparison of the middle category is monoidal. -/
instance compositeCodeMiddle_isMonoidal : NatTrans.IsMonoidal (compositeCodeMiddle c).hom :=
  cancelDecode_isMonoidal (algDecode T) (decodedCodeMiddle c)

/-- The coded comparison of the middle category decodes to that of the composite. -/
theorem decode_compositeCodeMiddle (b : BrCode B) :
    (algDecode T).map ((compositeCodeMiddle c).hom.app b) ≫
        (compositeCodeIso c).hom.app (𝟙_ (AlgCode C), (codedLeft D).obj b) ≫
          (compositeProj c).map (Functor.OplaxMonoidal.η (algDecode C) ×ₘ (decodedLeft D).hom.app
            b) =
      ((compositeCodeIso c).hom.app ((codedRight C).obj b, 𝟙_ (AlgCode D)) ≫
          (compositeProj c).map ((decodedRight C).hom.app b ×ₘ Functor.OplaxMonoidal.η (algDecode
            D))) ≫
        (compositeMiddleForget c).hom.app ((brDecode B).obj b) := by
  rw [compositeCodeMiddle, map_cancelDecode]
  refine ((congrArg (_ ≫ ·)
    (decodedInclRight_hom_app c _ (brDecode B) (leftForget D) (decodedLeft D) b).symm).trans
      ?_).trans
      (congrArg (· ≫ _)
        (decodedInclLeft_hom_app c _ (brDecode B) (rightForget C) (decodedRight C) b))
  simp only [decodedCodeMiddle, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom]
  exact comp_three_cancel (Iso.inv_hom_id_app _ _)

end BraidedDualizability.BrTensModel

end
