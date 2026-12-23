import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EckmannHiltonUnital
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectCells
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectMap
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.PointMonoidal

/-!
# Every plane on a point is that of a braided tensor category

On a plane on one point of either preorder composition along the first preorder is a unital
monoidal multiplication for composition along the second. So the only category is braided, and
splitting compares the plane with the constant plane of this braided category, hence with that of a
braided tensor category, by an equivalence.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeHom_objPlane`: every plane on a point maps to that
  of a braided tensor category by an equivalence.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] (A : Plane k (Fin 1) (Fin 1))

attribute [local instance] Plane.pointMonoidal Plane.compPairMonoidal
attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

/-- The only category of a plane on a point. -/
abbrev PointCat : Type (u + 1) := A.Cell 0 0 (le_refl (0 : Fin 1)) 0 0 (le_refl (0 : Fin 1))

/-- Composition along the first preorder on the only category, as a functor of pairs. -/
abbrev pointComp : PointCat A × PointCat A ⥤ PointCat A :=
  A.compPair 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))

/-- The only category, as both axes of composition along the first preorder. -/
def pointAxes : Axes (pointComp A) (𝟭 (PointCat A)) (𝟭 (PointCat A)) where
  left x := ((A.compUnitIso 0 (le_refl (0 : Fin 1))).app x).symm
  right x := ((A.unitCompIso 0 (le_refl (0 : Fin 1))).app x).symm
  left_naturality f := (A.compUnitIso 0 (le_refl (0 : Fin 1))).inv.naturality f
  right_naturality f := (A.unitCompIso 0 (le_refl (0 : Fin 1))).inv.naturality f
  left_tensor x y := by
    let U := A.compUnitIso 0 (le_refl (0 : Fin 1))
    have h := NatTrans.IsMonoidal.tensor (τ := U.hom) x y
    change 𝟙 _ ≫ U.inv.app (x ⊗ y) = (U.inv.app x ⊗ₘ U.inv.app y) ≫ μ (Prod.sectL _ _ ⋙ _) x y
    rw [Category.id_comp, ← cancel_mono (U.hom.app (x ⊗ y)), Category.assoc, h, Iso.inv_hom_id_app]
    simp [tensorHom_comp_tensorHom]
  right_tensor x y := by
    let U := A.unitCompIso 0 (le_refl (0 : Fin 1))
    have h := NatTrans.IsMonoidal.tensor (τ := U.hom) x y
    change 𝟙 _ ≫ U.inv.app (x ⊗ y) = (U.inv.app x ⊗ₘ U.inv.app y) ≫ μ (Prod.sectR _ _ ⋙ _) x y
    rw [Category.id_comp, ← cancel_mono (U.hom.app (x ⊗ y)), Category.assoc, h, Iso.inv_hom_id_app]
    simp [tensorHom_comp_tensorHom]
  left_unit := by
    let U := A.compUnitIso 0 (le_refl (0 : Fin 1))
    have h := NatTrans.IsMonoidal.unit (τ := U.hom)
    change (ε (pointComp A) ≫ (pointComp A).map (𝟙 _)) ≫ _ = 𝟙 _ at h
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact (Category.id_comp _).trans ((Iso.comp_hom_eq_id (U.app (𝟙_ _))).1 h).symm
  right_unit := by
    let U := A.unitCompIso 0 (le_refl (0 : Fin 1))
    have h := NatTrans.IsMonoidal.unit (τ := U.hom)
    change (ε (pointComp A) ≫ (pointComp A).map (𝟙 _)) ≫ _ = 𝟙 _ at h
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact (Category.id_comp _).trans ((Iso.comp_hom_eq_id (U.app (𝟙_ _))).1 h).symm

/-- The braiding on the only category. -/
@[implicit_reducible]
def pointBraided : BraidedCategory (PointCat A) :=
  (pointAxes A).braidedCategory

attribute [local instance] pointBraided

/-- The tensor product of the only category is bilinear. -/
theorem pointPreadditive : MonoidalPreadditive (PointCat A) :=
  A.pointMonoidalPreadditive 0 0 0 le_rfl

attribute [local instance] pointPreadditive

/-- The tensor product of the only category is linear. -/
theorem pointLinear : MonoidalLinear k (PointCat A) :=
  A.pointMonoidalLinear 0 0 0 le_rfl

/-- The tensor product of the only category preserves colimits on the left. -/
theorem pointTensorLeft (X : PointCat A) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  ((A.col 0 0 le_rfl).cocontinuous_left (i := 0) le_rfl le_rfl X).preservesColimits

/-- The tensor product of the only category preserves colimits on the right. -/
theorem pointTensorRight (X : PointCat A) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  ((A.col 0 0 le_rfl).cocontinuous_right (i := 0) le_rfl le_rfl X).preservesColimits

attribute [local instance] pointLinear pointTensorLeft pointTensorRight

/-- Splitting respects associativity of composition along the first preorder. -/
theorem pointSplit_assoc (x y z : PointCat A) :
    ((pointAxes A).split x y).hom ▷ z ≫ ((pointAxes A).split ((pointComp A).obj (x, y)) z).hom ≫
        (A.pairAssoc 0 le_rfl le_rfl le_rfl x y z).hom =
      (α_ x y z).hom ≫ x ◁ ((pointAxes A).split y z).hom ≫
        ((pointAxes A).split x ((pointComp A).obj (y, z))).hom := by
  let R := A.row 0 0 le_rfl
  refine (pointAxes A).split_assoc (fun a b c ↦ A.pairAssoc 0 le_rfl le_rfl le_rfl a b c)
    (fun {a a' b b' c c'} f g e ↦ ?_)
    (fun a a' b b' c c' ↦ A.pairAssoc_tensor 0 le_rfl le_rfl le_rfl a a' b b' c c')
    (fun a b ↦ ?_) (fun b c ↦ ?_) x y z
  · exact R.assoc_naturality le_rfl le_rfl le_rfl f g e
  · let U := A.compUnitIso 0 (le_refl (0 : Fin 1))
    let w := (A.unitPt 0 (0 : Fin 1)).hom
    have n := R.assoc_naturality le_rfl le_rfl le_rfl (𝟙 a) (𝟙 b) w
    have t := R.assoc_ru le_rfl le_rfl a b
    rw [← R.mulHom_id_left] at t
    rw [R.mulHom_id] at n
    have d := A.compPair_map_comp 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1)) (𝟙 a) (𝟙 a)
      ((pointComp A).map (𝟙 b ×ₘ w)) (A.pairRu 0 le_rfl b).hom
    rw [Category.comp_id] at d
    have e : (A.pairAssoc 0 le_rfl le_rfl le_rfl a b (𝟙_ _)).hom ≫
        (pointComp A).map (𝟙 a ×ₘ U.hom.app b) = U.hom.app ((pointComp A).obj (a, b)) :=
      (congrArg (_ ≫ ·) d.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) n.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t))))
    exact (Iso.comp_hom_eq_id
      ((pointComp A).mapIso (Iso.prod (Iso.refl a) (U.app b)))).1
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Iso.inv_hom_id_app U _)))
  · let U := A.unitCompIso 0 (le_refl (0 : Fin 1))
    let w := (A.unitPt 0 (0 : Fin 1)).hom
    have n := R.assoc_naturality le_rfl le_rfl le_rfl w (𝟙 b) (𝟙 c)
    have t := R.assoc_lu le_rfl le_rfl b c
    rw [← R.mulHom_id_right] at t
    rw [R.mulHom_id] at n
    have d := A.compPair_map_comp 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))
      ((pointComp A).map (w ×ₘ 𝟙 b)) (A.pairLu 0 le_rfl b).hom (𝟙 c) (𝟙 c)
    rw [Category.comp_id] at d
    have e : (A.pairAssoc 0 le_rfl le_rfl le_rfl (𝟙_ _) b c).hom ≫
        U.hom.app ((pointComp A).obj (b, c)) = (pointComp A).map (U.hom.app b ×ₘ 𝟙 c) :=
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t)))).trans d
    exact (Iso.comp_hom_eq_id (U.app ((pointComp A).obj (b, c)))).1
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
        ((pointComp A).mapIso (Iso.prod (U.app b) (Iso.refl c))).inv_hom_id))

/-- The map to the only point. -/
abbrev planeToPoint : Fin 1 →o Fin 1 := OrderHom.const (Fin 1) 0

/-- A plane on a point is its restriction to that point. -/
theorem restrict_planeToPoint : A.restrict planeToPoint planeToPoint = A := by
  rw [show planeToPoint = OrderHom.id from OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)]
  exact A.restrict_id

/-- The morphism of the row, splitting composition along the first preorder. -/
def pointRow : CollageHom ((A.row 0 0 le_rfl).restrict planeToPoint)
    (Collage.point ((A.row 0 0 le_rfl).hom 0 0 le_rfl)) where
  app _ _ _ := 𝟭 (PointCat A)
  cocontinuous _ _ _ := (CollageHom.id (A.row 0 0 le_rfl)).cocontinuous 0 0 le_rfl
  isEquivalence _ := inferInstanceAs (𝟭 (PointCat A)).IsEquivalence
  μ _ _ x y := (pointAxes A).split x y
  ε _ := A.unitPt 0 0
  μ_naturality_left {i j l} h h' := by
    intro (x : PointCat A) (x' : PointCat A) (f : x ⟶ x') (y : PointCat A)
    have e := (pointAxes A).split_naturality f (𝟙 y)
    change (f ⊗ₘ 𝟙 y) ≫ _ = _ at e
    rw [tensorHom_id] at e
    exact e.trans (congrArg (_ ≫ ·) ((A.row 0 0 le_rfl).mulHom_id_right le_rfl le_rfl f y))
  μ_naturality_right {i j l} h h' := by
    intro (x : PointCat A) (y : PointCat A) (y' : PointCat A) (g : y ⟶ y')
    have e := (pointAxes A).split_naturality (𝟙 x) g
    change (𝟙 x ⊗ₘ g) ≫ _ = _ at e
    rw [id_tensorHom] at e
    exact e.trans (congrArg (_ ≫ ·) ((A.row 0 0 le_rfl).mulHom_id_left le_rfl le_rfl x g))
  μ_assoc _ _ _ := pointSplit_assoc A
  μ_lu {i j} h (x : PointCat A) := by
    have n := (pointAxes A).split_naturality (A.unitPt 0 (0 : Fin 1)).hom (𝟙 x)
    change ((A.unitPt 0 (0 : Fin 1)).hom ⊗ₘ 𝟙 x) ≫ _ = _ at n
    rw [tensorHom_id] at n
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
    rw [(pointAxes A).split_id_one_left]
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (Iso.inv_hom_id_app (A.unitCompIso 0 (le_refl (0 : Fin 1))) x)).trans
      (Category.comp_id _)
  μ_ru {i j} h (x : PointCat A) := by
    have n := (pointAxes A).split_naturality (𝟙 x) (A.unitPt 0 (0 : Fin 1)).hom
    change (𝟙 x ⊗ₘ (A.unitPt 0 (0 : Fin 1)).hom) ≫ _ = _ at n
    rw [id_tensorHom] at n
    have s := (pointAxes A).split_one_right x
    change x ◁ 𝟙 _ ≫ _ = _ at s
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at s
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
    rw [s]
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (Iso.inv_hom_id_app (A.compUnitIso 0 (le_refl (0 : Fin 1))) x)).trans
      (Category.comp_id _)

/-- Splitting composition compares a plane on a point with a constant plane. -/
def pointSplitHom : PlaneHom (A.restrict planeToPoint planeToPoint)
    (braidedPlane ((A.row 0 0 le_rfl).hom 0 0 le_rfl) (Fin 1)) where
  row _ _ _ := pointRow A
  vμ := fun {p q r} _ _ {i j} _ _ _ ↦ Iso.refl _
  vε := fun _ {i j} _ ↦ Iso.refl _
  vequiv _ _ _ _ := inferInstanceAs (𝟭 (PointCat A)).IsEquivalence
  vμ_naturality_left := fun {p q r} _ _ {i j} _ {X X'} _ _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  vμ_naturality_right := fun {p q r} _ _ {i j} _ _ {Y Y'} _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  vμ_comp := fun {p q r} _ _ {i j l} _ _ (X Y X' Y' : PointCat A) ↦ by
    have t := (pointAxes A).split_tensorδ X X' Y Y'
    change _ ≫ (A.compμ 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1)) (X, X') (Y, Y')).hom = _ at t
    have e : tensorμ X Y X' Y' ≫
        (((pointAxes A).split X X').hom ⊗ₘ ((pointAxes A).split Y Y').hom) ≫ 𝟙 _ =
      (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 (X' ⊗ Y')) ≫ ((pointAxes A).split (X ⊗ Y) (X' ⊗ Y')).hom ≫
        (A.compμ 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1)) (X, X') (Y, Y')).inv := by
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      refine (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) t).trans ?_))
      exact tensorμ_tensorδ_assoc X Y X' Y' _
    simp only [tensorHom_def] at e
    exact e
  vμ_unit := fun {p q r} _ _ _ ↦ by
    have e : (λ_ (𝟙_ (PointCat A))).inv ≫
        ((A.unitPt 0 (0 : Fin 1)).hom ⊗ₘ (A.unitPt 0 (0 : Fin 1)).hom) ≫ 𝟙 _ =
        (A.unitPt 0 (0 : Fin 1)).hom ≫ (A.unitMul 0 (0 : Fin 1)).inv := by
      rw [Category.comp_id]
      refine (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (A.leftUnitor_unitPt 0 (0 : Fin 1)).symm).trans
        (Iso.inv_hom_id_assoc _ _)
    simp only [tensorHom_def] at e
    exact e
  vε_comp := fun _ {i j l} _ _ ↦ by
    have t := (pointAxes A).split_unit
    change _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ =
      (A.compε 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))).hom at t
    rw [id_tensorHom_id, Category.id_comp] at t
    have e : (λ_ (𝟙_ (PointCat A))).hom ≫ 𝟙 _ =
        (𝟙 (𝟙_ (PointCat A)) ⊗ₘ 𝟙 (𝟙_ (PointCat A))) ≫
          ((pointAxes A).split (𝟙_ _) (𝟙_ _)).hom ≫
            (A.compε 0 (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))).inv := by
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      refine (Iso.eq_comp_inv _).2 ((congrArg (_ ≫ ·) t.symm).trans ?_)
      exact Iso.hom_inv_id_assoc _ _
    simp only [tensorHom_def] at e
    exact e
  vε_unit _ _ := by
    have e : 𝟙 (𝟙_ (PointCat A)) ≫ 𝟙 _ =
        (A.unitPt 0 (0 : Fin 1)).hom ≫ (A.unitPt 0 (0 : Fin 1)).inv := by simp
    exact e
  vμ_assoc := fun {p q r s} _ _ _ {i j} _ (X Y Z : PointCat A) ↦ by
    have e : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ := by simp
    exact e
  vμ_lu := fun {p q} _ {i j} _ (X : PointCat A) ↦ by
    have e : 𝟙 (𝟙_ (PointCat A)) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom = (λ_ X).hom := by simp
    exact e
  vμ_ru := fun {p q} _ {i j} _ (X : PointCat A) ↦ by
    have e : X ◁ 𝟙 (𝟙_ (PointCat A)) ≫ 𝟙 _ ≫ (ρ_ X).hom = (ρ_ X).hom := by simp
    exact e

/-- The braided tensor category of a plane on a point. -/
def pointBrTens : PrTensor.BrTensCat k where
  carrier := PointCat A
  isPrTensor :=
    { locallyPresentable := inferInstanceAs (IsLocallyPresentable.{u}
        ((A.row 0 0 le_rfl).hom 0 0 le_rfl).Obj)
      monoidalPreadditiveB := pointPreadditive A
      monoidalLinear := pointLinear A
      preservesColimits_tensorLeft := pointTensorLeft A
      preservesColimits_tensorRight := pointTensorRight A }

/-- The comparison of a plane on a point with that of its braided tensor category. -/
def pointExhaustion : PlaneHom (A.restrict planeToPoint planeToPoint)
    (objPlane (pointBrTens A) (Fin 1)) :=
  letI : BraidedCategory ((A.row 0 0 (le_refl (0 : Fin 1))).hom 0 0 (le_refl (0 : Fin 1))).Obj :=
    pointBraided A
  letI : (brEncode (pointBrTens A)).IsEquivalence :=
    (TensorCat.codeEquivalence (tens (pointBrTens A).toTensCat)).isEquivalence_inverse
  letI F : ((A.row 0 0 (le_refl (0 : Fin 1))).hom 0 0 (le_refl (0 : Fin 1))).Obj ⥤
      BrCode (pointBrTens A) := brEncode (pointBrTens A)
  letI : F.Braided := brEncodeBraided (pointBrTens A)
  letI : F.IsEquivalence := inferInstanceAs (brEncode (pointBrTens A)).IsEquivalence
  (pointSplitHom A).comp (braidedPlaneMap
    (A := (A.row 0 0 (le_refl (0 : Fin 1))).hom 0 0 (le_refl (0 : Fin 1)))
    (B := TensorCat.code (tens (pointBrTens A).toTensCat))
    (Fin 1) F (TensorCat.isCocontinuousLinear_encode _))

/-- Every plane on a point maps to that of a braided tensor category by an equivalence. -/
theorem exists_planeHom_objPlane :
    ∃ (X : PrTensor.BrTensCat k) (F : PlaneHom A (objPlane X (Fin 1))),
      ∀ (p q : Fin 1) (g : p ≤ q) (i j : Fin 1) (h : i ≤ j), (F.box g h).IsEquivalence := by
  rw [← restrict_planeToPoint A]
  refine ⟨pointBrTens A, pointExhaustion A, fun p q g i j h ↦ ?_⟩
  obtain rfl : p = q := Subsingleton.elim _ _
  exact (pointExhaustion A).vequiv p i j h

end BraidedDualizability.BrTensModel

end
