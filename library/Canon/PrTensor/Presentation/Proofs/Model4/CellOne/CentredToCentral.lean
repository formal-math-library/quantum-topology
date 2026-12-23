import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralPair
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.RegularCode
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralFunctor

/-!
# Every centred collage on a point is that of a central algebra

The only cell of a centred collage on a point is a tensor category in the presentable setting, and
the two systems are functors to its centre, centralizing each other. Precomposed with encoding they
give a central algebra, whose centred collage receives the given one by encoding.

## Main definitions

* `BraidedDualizability.BrTensModel.pointAlg`: the central algebra of a centred collage on a point.
* `BraidedDualizability.BrTensModel.pointExhaustionHom`: the morphism to its centred collage.

## Main results

* `BraidedDualizability.BrTensModel.exists_centredHom_centralCollage`: every centred collage on a
  point over the codes of two braided tensor categories maps to that of a central algebra, by a
  morphism which is an equivalence on the cells.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

section Push

variable {T : Type (u + 1)} [Category.{u} T] [MonoidalCategory T]
  {T' : Type (u + 1)} [Category.{u} T'] [MonoidalCategory T']
  (D : T' ⥤ T) [D.Monoidal] [D.Full] [D.Faithful] (E : T ⥤ T') [E.Monoidal]
  (η : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal η.hom]

/-- The pushed crossing at an image is the image of the crossing. -/
theorem pushCrossing_image (z : Center T) (m : T) :
    μ E z.1 m ≫ E.map (z.2.β m).hom =
      (pushCrossing D E η z.1 z.2.β (E.obj m)).hom ≫ μ E m z.1 := by
  apply D.map_injective
  simp only [D.map_comp, map_pushCrossing, Category.assoc]
  rw [← cancel_mono ((pushApp D E η (m ⊗ z.1)).hom), ← cancel_epi (μ D (E.obj z.1) (E.obj m))]
  simp only [Category.assoc, pushIso_naturality, Functor.Monoidal.μ_δ_assoc,
    pushIso_tensor, pushIso_tensor_assoc]
  rw [tensorHom_def, tensorHom_def']
  simp

end Push

variable {k : Type u} [Field k]

section System

variable {B : Collage k (Fin 1)} {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (S : CentralSystem B A br)

attribute [local instance] Collage.monoidal CentralSystem.objMonoidal

/-- The half-braiding given by the crossings of a central system at a point. -/
def sysHalfBraiding (a : A) : HalfBraiding ((S.obj 0).obj a) where
  β X := S.cross le_rfl a X
  monoidal X Y := S.cross_comp le_rfl le_rfl a X Y
  naturality f := S.cross_naturality_right le_rfl a f

theorem sysHalfBraiding_map {a b : A} (f : a ⟶ b) (U : B.Cell 0 0 le_rfl) :
    (S.obj 0).map f ▷ U ≫ ((sysHalfBraiding S b).β U).hom =
      ((sysHalfBraiding S a).β U).hom ≫ U ◁ (S.obj 0).map f :=
  S.cross_naturality_left le_rfl f U

/-- The functor of a central system at a point, into the centre of the cell. -/
def sysCenter : A ⥤ Center (B.Cell 0 0 le_rfl) :=
  Center.liftFunctor (S.obj 0) (sysHalfBraiding S) (sysHalfBraiding_map S)

/-- The functor of a central system into the centre is monoidal. -/
instance sysCenterMonoidal : (sysCenter S).Monoidal :=
  Center.liftFunctorMonoidal (S.obj 0) (sysHalfBraiding S) (sysHalfBraiding_map S)
    (fun U ↦ (S.cross_tensorUnit le_rfl U).trans (Category.assoc _ _ _).symm)
    (fun a a' U ↦ by
      refine (S.cross_tensor le_rfl a a' U).trans ?_
      simp only [Category.assoc]
      rfl)

/-- The functor of a central system into the centre carries `br` to the braiding. -/
theorem sysCenter_br (a a' : A) : μ (sysCenter S) a a' ≫ (sysCenter S).map (br a a').hom =
    (β_ ((sysCenter S).obj a) ((sysCenter S).obj a')).hom ≫ μ (sysCenter S) a' a :=
  Center.ext _ _ (S.cross_braiding 0 a a').symm

end System

variable {X Y : PrTensor.BrTensCat k} (M : CentredCollage k (Fin 1) (BrCode X) (BrCode Y))

attribute [local instance] Collage.monoidal

/-- The tensor category of the only cell. -/
@[reducible]
def pointTens : PrTensor.TensCat k where
  carrier := M.collage.Cell 0 0 le_rfl
  isPrTensor :=
    letI := M.collage.monoidalPreadditive 0
    { locallyPresentable := inferInstanceAs (IsLocallyPresentable.{u}
        (M.collage.hom 0 0 le_rfl).Obj)
      monoidalPreadditiveB := M.collage.monoidalPreadditive 0
      monoidalLinear := M.collage.monoidalLinear 0
      preservesColimits_tensorLeft := fun x ↦
        (M.collage.cocontinuous_left le_rfl le_rfl x).preservesColimits
      preservesColimits_tensorRight := fun x ↦
        (M.collage.cocontinuous_right le_rfl le_rfl x).preservesColimits }

/-- The system of the first category, as a functor to the centre of the tensor category. -/
abbrev leftToCenter : BrCode X ⥤ Center (pointTens M).carrier := sysCenter M.left

/-- The system of the second category, as a functor to the centre of the tensor category. -/
abbrev rightToCenter : BrCode Y ⥤ Center (pointTens M).carrier := sysCenter M.right

/-- The system of the first category is braided. -/
instance leftToCenterBraided : (leftToCenter M).Braided :=
  { toMonoidal := sysCenterMonoidal M.left
    braided := sysCenter_br M.left }

/-- The system of the second category is monoidal. -/
instance rightToCenterMonoidal : (rightToCenter M).Monoidal := sysCenterMonoidal M.right

theorem rightToCenter_braided (y y' : Y.carrier) :
    μ (brEncode Y ⋙ rightToCenter M) y y' ≫
        (brEncode Y ⋙ rightToCenter M).map (Y.braided.braiding y' y).inv =
      (β_ ((brEncode Y ⋙ rightToCenter M).obj y) ((brEncode Y ⋙ rightToCenter M).obj y')).hom ≫
        μ (brEncode Y ⋙ rightToCenter M) y' y := by
  have he : μ (brEncode Y) y y' ≫ (brEncode Y).map (β_ y' y).inv =
      (β_ ((brEncode Y).obj y') ((brEncode Y).obj y)).inv ≫ μ (brEncode Y) y' y := by
    rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  let R := rightToCenter M
  change (μ R _ _ ≫ R.map (μ (brEncode Y) y y')) ≫ R.map ((brEncode Y).map (β_ y' y).inv) =
    _ ≫ μ R _ _ ≫ R.map (μ (brEncode Y) y' y)
  rw [Category.assoc, ← R.map_comp, he, R.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact sysCenter_br M.right _ _

/-- The central algebra of a centred collage on a point. -/
@[reducible]
def pointAlg : PrTensor.CentralAlg X Y :=
  ofPair (pointTens M) (brEncode X ⋙ leftToCenter M) (brEncode Y ⋙ rightToCenter M)
    (rightToCenter_braided M)
    (fun x y ↦ Center.ext _ _ (M.centralize 0 ((brEncode X).obj x) ((brEncode Y).obj y)))
    (show PrTensor.IsCocontinuousLinear k (brEncode X ⋙ M.left.obj 0) from
      have h := (TensorCat.isCocontinuousLinear_encode (tens X.toTensCat)).comp
        (M.left.cocontinuous 0)
      ⟨h.additive, h.linear, h.preservesColimits⟩)
    (show PrTensor.IsCocontinuousLinear k (brEncode Y ⋙ M.right.obj 0) from
      have h := (TensorCat.isCocontinuousLinear_encode (tens Y.toTensCat)).comp
        (M.right.cocontinuous 0)
      ⟨h.additive, h.linear, h.preservesColimits⟩)

section Compare

variable {B : Collage k (Fin 1)} {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (S : CentralSystem B A br)
  (P : PrCode k) [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj] [MonoidalLinear k P.Obj]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (D : P.Obj ⥤ B.Cell 0 0 le_rfl) [D.Monoidal] [D.Full] [D.Faithful]
  (E : B.Cell 0 0 le_rfl ⥤ P.Obj) [E.Monoidal] [E.IsEquivalence]
  (η : E ⋙ D ≅ 𝟭 (B.Cell 0 0 le_rfl)) [NatTrans.IsMonoidal η.hom]
  (hE : IsCocontinuousLinear k E)

/-- The map to the only point. -/
abbrev toOnlyPoint : Fin 1 →o Fin 1 := OrderHom.const (Fin 1) 0

/-- Encoding, as a morphism from the collage to that of the code. -/
def encodeCollageHom : CollageHom (B.restrict toOnlyPoint) (Collage.point P) where
  app _ _ _ := E
  cocontinuous _ _ _ := hE
  isEquivalence _ := inferInstanceAs E.IsEquivalence
  μ _ _ X Y := Functor.Monoidal.μIso E X Y
  ε _ := Functor.Monoidal.εIso E
  μ_naturality_left _ _ _ _ f Y := μ_natural_left E f Y
  μ_naturality_right _ _ X _ _ g := μ_natural_right E X g
  μ_assoc _ _ _ X Y Z := Functor.LaxMonoidal.associativity E X Y Z
  μ_lu _ X := (Functor.LaxMonoidal.left_unitality E X).symm
  μ_ru _ X := (Functor.LaxMonoidal.right_unitality E X).symm

variable {G : A ⥤ Center P.Obj} [G.Monoidal]
  (hG : IsCocontinuousLinear k (G ⋙ Center.forget P.Obj))
  (hbr : ∀ a a' : A, μ G a a' ≫ G.map (br a a').hom =
    (β_ (G.obj a) (G.obj a')).hom ≫ μ G a' a)
  (θ : G ≅ sysCenter S ⋙ centerPush D E η) [NatTrans.IsMonoidal θ.hom]

/-- A functor to the centre of the code isomorphic to the pushed system gives a compatible
system along encoding. -/
def compatEncode : CentralSystem.Compat (encodeCollageHom (B := B) P E hE)
    (S.restrict toOnlyPoint) (centralSystemOfCenter P G hG hbr) where
  iso _ a := (Center.forget P.Obj).mapIso (θ.app a)
  naturality _ _ _ f := congrArg Center.Hom.f (θ.hom.naturality f)
  iso_μ _ a a' := by
    have h := congrArg Center.Hom.f (NatTrans.IsMonoidal.tensor (τ := θ.hom) a a')
    change ((θ.hom.app a).f ▷ _ ≫ _ ◁ (θ.hom.app a').f) ≫ μ E _ _ ≫ E.map (S.μ 0 a a').hom =
      (μ G a a').f ≫ (θ.hom.app (a ⊗ a')).f
    rw [← MonoidalCategory.tensorHom_def]
    refine Eq.trans ?_ h.symm
    change (_ ⊗ₘ _) ≫ _ = (_ ⊗ₘ _) ≫ ((μ E _ _ ≫ E.map (𝟙 _)) ≫ E.map (S.μ 0 a a').hom)
    simp
    rfl
  iso_ε _ := by
    have h := congrArg Center.Hom.f (NatTrans.IsMonoidal.unit (τ := θ.hom))
    change (ε G).f ≫ (θ.hom.app _).f = ε E ≫ E.map (S.ε 0).hom
    refine h.trans ?_
    change (ε E ≫ E.map (𝟙 _)) ≫ E.map (S.ε 0).hom = _
    simp
  iso_cross := fun {p q} _ a x ↦ by
    have h := (θ.hom.app a).comm (E.obj x)
    have hp := pushCrossing_image D E η ((sysCenter S).obj a) x
    change (θ.hom.app a).f ▷ E.obj x ≫ μ E _ x ≫ E.map (S.cross le_rfl a x).hom =
      ((G.obj a).2.β (E.obj x)).hom ≫ E.obj x ◁ (θ.hom.app a).f ≫ μ E x _
    refine (congrArg (_ ≫ ·) hp).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact Category.assoc _ _ _

end Compare

/-- The category of the code of the only cell. -/
abbrev PointCode : Type (u + 1) := (TensorCat.code (tens (pointTens M))).Obj

/-- Decoding to the only cell. -/
abbrev pointDecode : PointCode M ⥤ (pointTens M).carrier :=
  TensorCat.decode (tens (pointTens M))

/-- Encoding of the only cell. -/
abbrev pointEncode : (pointTens M).carrier ⥤ PointCode M :=
  TensorCat.encode (tens (pointTens M))

/-- Decoding to the only cell is monoidal. -/
instance pointDecodeMonoidal : (pointDecode M).Monoidal := decodeMonoidal _

/-- Encoding of the only cell is monoidal. -/
instance pointEncodeMonoidal : (pointEncode M).Monoidal := encodeMonoidal _

instance : (pointDecode M).IsEquivalence :=
  (TensorCat.codeEquivalence (tens (pointTens M))).isEquivalence_functor

instance : (pointEncode M).IsEquivalence :=
  (TensorCat.codeEquivalence (tens (pointTens M))).isEquivalence_inverse

/-- The comparison of encoding and decoding the only cell with the identity. -/
abbrev pointEncodeDecodeIso : pointEncode M ⋙ pointDecode M ≅ 𝟭 (pointTens M).carrier :=
  TensorCat.encodeDecodeIso (tens (pointTens M))

instance : NatTrans.IsMonoidal (pointEncodeDecodeIso M).hom := encodeDecodeIso_isMonoidal _

/-- Objects with half-braidings of the only cell, pushed to its code. -/
abbrev pointPush : Center (pointTens M).carrier ⥤ Center (PointCode M) :=
  centerPush (pointDecode M) (pointEncode M) (pointEncodeDecodeIso M)

/-- The first restriction of the algebra of a centred collage. -/
def pointAlgLeft : X.carrier ⥤ Center (pointTens M).carrier := (pointAlg M).left

/-- The first restriction is monoidal. -/
instance pointAlgLeftMonoidal : (pointAlgLeft M).Monoidal :=
  (leftBraided (pointAlg M)).toMonoidal

/-- The comparison of the first restriction with the system. -/
def pointAlgLeftIso : pointAlgLeft M ≅ brEncode X ⋙ leftToCenter M :=
  pairLeftIso (A := X) (B := Y) (pointTens M) (brEncode X ⋙ leftToCenter M)
    (brEncode Y ⋙ rightToCenter M) (rightToCenter_braided M) _ _ _

instance : NatTrans.IsMonoidal (pointAlgLeftIso M).hom :=
  pairLeftIso_isMonoidal (A := X) (B := Y) (pointTens M) (brEncode X ⋙ leftToCenter M)
    (brEncode Y ⋙ rightToCenter M) (rightToCenter_braided M) _ _ _

/-- The second restriction of the algebra of a centred collage, for the category itself. -/
def pointAlgRight : Y.carrier ⥤ Center (pointTens M).carrier := (pointAlg M).right

/-- The second restriction is monoidal. -/
instance pointAlgRightMonoidal : (pointAlgRight M).Monoidal :=
  rightMonoidal (pointAlg M)

/-- The comparison of the second restriction with the system. -/
def pointAlgRightIso : pointAlgRight M ≅ brEncode Y ⋙ rightToCenter M :=
  pairRightIso (A := X) (B := Y) (pointTens M) (brEncode X ⋙ leftToCenter M)
    (brEncode Y ⋙ rightToCenter M) (rightToCenter_braided M) _ _ _

instance : NatTrans.IsMonoidal (pointAlgRightIso M).hom :=
  pairRightIso_isMonoidal (A := X) (B := Y) (pointTens M) (brEncode X ⋙ leftToCenter M)
    (brEncode Y ⋙ rightToCenter M) (rightToCenter_braided M) _ _ _

/-- The first coded functor of the algebra of a centred collage is the pushed system. -/
def leftPointIso :
    brDecode X ⋙ pointAlgLeft M ⋙ pointPush M ≅ leftToCenter M ⋙ pointPush M :=
  Functor.isoWhiskerLeft (brDecode X)
      (Functor.isoWhiskerRight (pointAlgLeftIso M) (pointPush M) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight brDecodeEncodeIso (leftToCenter M ⋙ pointPush M) ≪≫
    Functor.leftUnitor _

instance : NatTrans.IsMonoidal (leftPointIso M).hom := by
  unfold leftPointIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The second coded functor of the algebra of a centred collage is the pushed system. -/
def rightPointIso :
    brDecode Y ⋙ pointAlgRight M ⋙ pointPush M ≅ rightToCenter M ⋙ pointPush M :=
  Functor.isoWhiskerLeft (brDecode Y)
      (Functor.isoWhiskerRight (pointAlgRightIso M) (pointPush M) ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight brDecodeEncodeIso (rightToCenter M ⋙ pointPush M) ≪≫
    Functor.leftUnitor _

instance : NatTrans.IsMonoidal (rightPointIso M).hom := by
  unfold rightPointIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The first coded functor carries the braiding to the braiding. -/
theorem leftSystem_braided (a a' : BrCode X) :
    μ (brDecode X ⋙ pointAlgLeft M ⋙ pointPush M) a a' ≫
        (brDecode X ⋙ pointAlgLeft M ⋙ pointPush M).map (β_ a a').hom =
      (β_ ((brDecode X ⋙ pointAlgLeft M ⋙ pointPush M).obj a)
          ((brDecode X ⋙ pointAlgLeft M ⋙ pointPush M).obj a')).hom ≫
        μ (brDecode X ⋙ pointAlgLeft M ⋙ pointPush M) a' a :=
  (codedLeftCenterBraided (pointAlg M)).braided a a'

/-- The morphism from the centred collage on a point to that of its algebra, by encoding. -/
def pointExhaustionHom :
    CentredCollage.Hom (M.restrict toOnlyPoint) (centralCollage (pointAlg M)) where
  hom := encodeCollageHom (B := M.collage) (TensorCat.code (tens (pointTens M)))
    (pointEncode M) (TensorCat.isCocontinuousLinear_encode (tens (pointTens M)))
  left := compatEncode M.left (TensorCat.code (tens (pointTens M))) (pointDecode M)
    (pointEncode M) (pointEncodeDecodeIso M) _
    (G := brDecode X ⋙ pointAlgLeft M ⋙ pointPush M)
    (isCocontinuousLinear_codedLeft (pointAlg M))
    (leftSystem_braided M)
    (leftPointIso M)
  right := compatEncode M.right (TensorCat.code (tens (pointTens M))) (pointDecode M)
    (pointEncode M) (pointEncodeDecodeIso M) _
    (G := brDecode Y ⋙ pointAlgRight M ⋙ pointPush M)
    (isCocontinuousLinear_codedRight (pointAlg M)) (codedRight_braided (pointAlg M))
    (rightPointIso M)

/-- Every centred collage on a point is, by encoding, that of a central algebra. -/
theorem exists_centredHom_centralCollage :
    ∃ (C : PrTensor.CentralAlg X Y) (F : CentredCollage.Hom M (centralCollage C)),
      ∀ (p q : Fin 1) (h : p ≤ q), (F.hom.app p q h).IsEquivalence := by
  have h : (toOnlyPoint : Fin 1 →o Fin 1) = OrderHom.id := by ext i; fin_cases i; rfl
  refine ⟨pointAlg M, ?_⟩
  have e : M.restrict toOnlyPoint = M := by rw [h]; rfl
  exact e ▸ ⟨pointExhaustionHom M, fun _ _ _ ↦ inferInstanceAs (pointEncode M).IsEquivalence⟩

end BraidedDualizability.BrTensModel
