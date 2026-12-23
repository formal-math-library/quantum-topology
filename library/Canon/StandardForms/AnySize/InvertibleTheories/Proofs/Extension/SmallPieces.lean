import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Extension.LiftTarget
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Pieces
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The small pieces of a target

The small pieces of a target of any universe form a directed set, and each of them is the lift of a
small target.  They are final among all small targets that map to the large one, because the image
of a small target lies in a small piece.

## Main definitions

* `StandardForms.AnySize.SmallPiece C`: the small pieces of `C`, ordered by inclusion.
* `StandardForms.AnySize.SmallPiece.model Y`: a small target whose lift is the piece `Y`.
* `StandardForms.AnySize.toSmallTargets C`: the small pieces among the small targets over `C`.

## Main results

* `StandardForms.AnySize.final_toSmallTargets`
-/

universe w

open CategoryTheory HigherCat CobordismProgram CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- The inclusion of a piece is a monomorphism. -/
theorem eq_of_comp_pieceIncl {B C : Target.{w} n} {Y : SubDiagram (Functor.uncurry.obj C.obj)}
    {hY : RetractsCountable Y} {f g : B ⟶ piece C Y hY}
    (h : f ≫ pieceIncl C Y hY = g ≫ pieceIncl C Y hY) : f = g := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => NatTrans.ext (funext fun K =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      Y.curriedIncl_injective a K m ?_)))
  exact congrArg (fun t : B ⟶ C => ((t.hom.app a).app K).app m x) h

/-- A map of targets whose image lies in a piece factors through it. -/
theorem exists_comp_pieceIncl_eq {B C : Target.{w} n} (f : B ⟶ C)
    {Y : SubDiagram (Functor.uncurry.obj C.obj)} (hY : RetractsCountable Y)
    (h : SubDiagram.range (Functor.uncurry.map f.hom) ≤ Y) :
    ∃ g : B ⟶ piece C Y hY, g ≫ pieceIncl C Y hY = f := by
  obtain ⟨g, hg⟩ := Y.exists_lift (Functor.uncurry.map f.hom) fun K m x => h (K, m) ⟨x, rfl⟩
  refine ⟨ObjectProperty.homMk ((Functor.currying.unitIso.app B.obj).hom ≫ Functor.curry.map g),
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => NatTrans.ext (funext fun K =>
      SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)))⟩
  exact congrArg (fun t : Functor.uncurry.obj B.obj ⟶ Functor.uncurry.obj C.obj =>
    (t.app (a, K)).app m x) hg

/-- The **small pieces** of a target, ordered by inclusion. -/
def SmallPiece (C : Target.{w} n) : Type w :=
  {Y : SubDiagram (Functor.uncurry.obj C.obj) // Y.IsSmall ∧ RetractsCountable Y}

namespace SmallPiece

variable {C : Target.{w} n}

instance : PartialOrder (SmallPiece C) :=
  Subtype.partialOrder _

/-- Above every small subdiagram there is a small piece. -/
theorem exists_le (T : SubDiagram (Functor.uncurry.obj C.obj)) (hT : T.IsSmall) :
    ∃ Y : SmallPiece C, T ≤ Y.1 := by
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma T hT
  exact ⟨⟨Y, hY, hret⟩, hTY⟩

instance : Nonempty (SmallPiece C) :=
  ⟨(exists_le ⊥ fun _ => inferInstanceAs (Small.{0} (∅ : Set _))).choose⟩

instance : IsDirectedOrder (SmallPiece C) where
  directed Y Y' := by
    obtain ⟨Z, hZ⟩ := exists_le (Y.1 ⊔ Y'.1) (Y.2.1.sup Y'.2.1)
    exact ⟨Z, le_sup_left.trans hZ, le_sup_right.trans hZ⟩

/-- A small piece as a target. -/
abbrev target (Y : SmallPiece C) : Target.{w} n :=
  piece C Y.1 Y.2.2

/-- The inclusion of a small piece. -/
abbrev incl (Y : SmallPiece C) : Y.target ⟶ C :=
  pieceIncl C Y.1 Y.2.2

/-- A small piece is the lift of a small target. -/
theorem exists_model (Y : SmallPiece C) :
    ∃ Z : Target.{0} n, Nonempty ((liftTarget.{w} n).obj Z ≅ Y.target) := by
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.1.curried Y.2.1.small_curried
    Y.target.property
  exact ⟨⟨Z, hZ⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- A small target whose lift is a given small piece. -/
def model (Y : SmallPiece C) : Target.{0} n :=
  Y.exists_model.choose

/-- The lift of the small target is the small piece. -/
def iso (Y : SmallPiece C) : (liftTarget.{w} n).obj Y.model ≅ Y.target :=
  Y.exists_model.choose_spec.some

/-- The inclusion of a small piece into a larger one. -/
def mapLe {Y Y' : SmallPiece C} (h : Y ≤ Y') : Y.target ⟶ Y'.target :=
  ObjectProperty.homMk (Functor.curry.map (SubDiagram.mapLe h))

/-- The inclusions of small pieces are compatible. -/
theorem mapLe_incl {Y Y' : SmallPiece C} (h : Y ≤ Y') : mapLe h ≫ Y'.incl = Y.incl :=
  rfl

/-- The map of small targets given by the inclusion of a small piece into a larger one. -/
def modelMap {Y Y' : SmallPiece C} (h : Y ≤ Y') : Y.model ⟶ Y'.model :=
  (liftTargetFullyFaithful n).preimage (Y.iso.hom ≫ mapLe h ≫ Y'.iso.inv)

/-- Its lift is the inclusion. -/
theorem map_modelMap {Y Y' : SmallPiece C} (h : Y ≤ Y') :
    (liftTarget.{w} n).map (modelMap h) = Y.iso.hom ≫ mapLe h ≫ Y'.iso.inv :=
  (liftTargetFullyFaithful n).map_preimage _

/-- The lifts of the small targets map to `C` compatibly. -/
theorem map_modelMap_incl {Y Y' : SmallPiece C} (h : Y ≤ Y') :
    (liftTarget.{w} n).map (modelMap h) ≫ Y'.iso.hom ≫ Y'.incl = Y.iso.hom ≫ Y.incl := by
  rw [map_modelMap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, mapLe_incl]

/-- Two maps to the small target of a piece are equal when they are so in `C`. -/
theorem hom_ext {Z : Target.{0} n} {Y : SmallPiece C} {f g : Z ⟶ Y.model}
    (h : (liftTarget.{w} n).map f ≫ Y.iso.hom ≫ Y.incl =
      (liftTarget.{w} n).map g ≫ Y.iso.hom ≫ Y.incl) : f = g := by
  refine (liftTargetFullyFaithful n).map_injective ((cancel_mono Y.iso.hom).1
    (eq_of_comp_pieceIncl (hY := Y.2.2) ?_))
  rw [Category.assoc, Category.assoc, h]

/-- There is at most one map over `C` from a small target to the small target of a piece. -/
theorem arrow_ext {A : CostructuredArrow (liftTarget.{w} n) C} {Y : SmallPiece C}
    (f g : A ⟶ CostructuredArrow.mk (Y.iso.hom ≫ Y.incl)) : f = g :=
  CostructuredArrow.hom_ext _ _
    (hom_ext ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm))

end SmallPiece

/-- The small pieces of `C`, as a functor to the small targets whose lifts map to `C`. -/
def toSmallTargets (C : Target.{w} n) : SmallPiece C ⥤ CostructuredArrow (liftTarget.{w} n) C where
  obj Y := CostructuredArrow.mk (Y.iso.hom ≫ Y.incl)
  map h := CostructuredArrow.homMk (SmallPiece.modelMap (leOfHom h))
    (SmallPiece.map_modelMap_incl (leOfHom h))
  map_id _ := SmallPiece.arrow_ext _ _
  map_comp _ _ := SmallPiece.arrow_ext _ _

/-- **The small pieces are final** among the small targets over `C`. -/
instance final_toSmallTargets (C : Target.{w} n) : (toSmallTargets C).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun Z => ?_) fun {Z Y} s s' =>
    ⟨Y, 𝟙 Y, SmallPiece.arrow_ext _ _⟩
  obtain ⟨Y, hY⟩ := SmallPiece.exists_le (SubDiagram.range (Functor.uncurry.map Z.hom.hom))
    (isSmall_range _ fun _ _ => inferInstanceAs (Small.{0} (ULift.{w} _)))
  obtain ⟨g, hg⟩ := exists_comp_pieceIncl_eq Z.hom Y.2.2 hY
  refine ⟨Y, ⟨CostructuredArrow.homMk ((liftTargetFullyFaithful n).preimage (g ≫ Y.iso.inv)) ?_⟩⟩
  rw [Functor.FullyFaithful.map_preimage]
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Y.iso.inv_hom_id_assoc _)).trans hg)

end StandardForms.AnySize
