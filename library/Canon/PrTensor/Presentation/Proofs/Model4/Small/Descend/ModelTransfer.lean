import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Cells
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Model
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# The family to a small model

A map to the lift of an n-uple simplicial space of a smaller universe gives a family of maps to
the space itself. When the map is a levelwise weak equivalence of complete spaces, the family meets
every class of objects, reflects equivalence of objects, and its families of arrows factor in the
same way.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.UTrans.ofDown`: the family of a map to a lift.

## Main results

* `BraidedDualizability.BrTensModel.Small.UTrans.exists_isEquivalentObj_of_factor`
* `BraidedDualizability.BrTensModel.Small.UTrans.isEquivalentObj_of_factor`
* `BraidedDualizability.BrTensModel.Small.UTrans.commutes_homSpace_factor`
-/

universe w v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.BrTensModel.Small

open Transport

namespace UHom

/-- The comparison of the lift of a simplicial set with the simplicial set. -/
def down (Y : SSet.{w}) : UHom (SSet.uliftFunctor.{v}.obj Y) Y where
  app _ x := x.down
  naturality _ _ := rfl

/-- The comparison of the lift of a simplicial set is bijective. -/
theorem bijective_down (Y : SSet.{w}) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((down.{w, v} Y).app m) :=
  Equiv.ulift.bijective

end UHom

namespace UTrans

variable {n : ℕ}

/-- The comparison of the lift of an n-uple simplicial space with the space. -/
def down (Y : NUpleSimplicialSpace.{w} n) :
    UTrans (Y ⋙ SSet.uliftFunctor.{v} : NUpleSimplicialSpace.{max w v} n) Y where
  app _ := UHom.down _
  natural _ _ _ := rfl

/-- The comparison of the lift of an n-uple simplicial space is bijective. -/
theorem isBijective_down (Y : NUpleSimplicialSpace.{w} n) : (down.{w, v} Y).IsBijective :=
  fun _ => UHom.bijective_down _

/-- The family of a map to a lift. -/
def ofDown {X : NUpleSimplicialSpace.{max w v} n} {Y : NUpleSimplicialSpace.{w} n}
    (r : X ⟶ Y ⋙ SSet.uliftFunctor.{v}) : UTrans X Y where
  app j :=
    { app := fun m x => ((r.app j).app m x).down
      naturality := fun g x => congrArg ULift.down (NatTrans.naturality_apply (r.app j) g x) }
  natural φ m x :=
    congrArg ULift.down (ConcreteCategory.congr_hom (congr_app (r.naturality φ) m) x)

/-- The family of a map to a lift is the map followed by the comparison. -/
theorem commutes_ofDown {X : NUpleSimplicialSpace.{max w v} n} {Y : NUpleSimplicialSpace.{w} n}
    (r : X ⟶ Y ⋙ SSet.uliftFunctor.{v}) : (ofDown r).Commutes (down Y) r (𝟙 Y) :=
  fun _ _ _ => rfl

section Factor

variable {X Z : NUpleSimplicialSpace.{max w v} n} {Y : NUpleSimplicialSpace.{w} n}
  {T : UTrans X Y} {D : UTrans Z Y} {f : X ⟶ Z}

/-- A family which factors as a levelwise weak equivalence of complete spaces and a bijective
family meets every class of objects. -/
theorem exists_isEquivalentObj_of_factor (hT : T.Commutes D f (𝟙 Y)) (hD : D.IsBijective)
    (hf : IsCompleteEquivalence f) (y : Y.Obj) : ∃ x, IsEquivalentObj Y (T.obj x) y := by
  obtain ⟨z, rfl⟩ := D.obj_surjective hD y
  obtain ⟨x, hx⟩ := hf.exists_isEquivalentObj id (fun x => ⟨x, isEquivalentObj_self X x⟩) z
  exact ⟨x, D.isEquivalentObj (obj_objMap hT x) rfl hx⟩

/-- A family which factors as a levelwise weak equivalence of complete spaces and a bijective
family reflects equivalence of objects. -/
theorem isEquivalentObj_of_factor (hT : T.Commutes D f (𝟙 Y)) (hD : D.IsBijective)
    (hf : IsCompleteEquivalence f) {x x' : X.Obj}
    (h : IsEquivalentObj Y (T.obj x) (T.obj x')) : IsEquivalentObj X x x' :=
  hf.isEquivalentObj_of_map ((D.inv hD).isEquivalentObj
    ((congrArg (D.inv hD).obj (obj_objMap hT x).symm).trans (D.inv_obj hD _))
    ((congrArg (D.inv hD).obj (obj_objMap hT x').symm).trans (D.inv_obj hD _)) h)

end Factor

/-- A factorisation of a family gives one of its families of arrows. -/
theorem commutes_homSpace_factor {X Z : NUpleSimplicialSpace.{max w v} (n + 1)}
    {Y : NUpleSimplicialSpace.{w} (n + 1)} {T : UTrans X Y} {D : UTrans Z Y} {f : X ⟶ Z}
    (hT : T.Commutes D f (𝟙 Y)) {x x' : X.Obj} {y y' : Y.Obj} (hx : T.obj x = y)
    (hx' : T.obj x' = y') :
    (T.homSpace hx hx').Commutes
      (D.homSpace ((obj_objMap hT x).trans hx) ((obj_objMap hT x').trans hx'))
      (homSpaceMap f x x') (𝟙 (Y.homSpace y y')) := by
  rw [← homSpaceMap_id Y y y']
  exact hT.homSpaceMap hx hx' ((obj_objMap hT x).trans hx) ((obj_objMap hT x').trans hx')

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The families of a map to a lift of a diagram commute with the maps of the two diagrams. -/
theorem commutes_map_ofDown
    (r : A ⟶ B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}) {m m' : SegalGamma}
    (φ : m ⟶ m') : (ofDown (r.app m)).Commutes (ofDown (r.app m')) (A.map φ) (B.map φ) :=
  fun j i x => congrArg ULift.down
    (ConcreteCategory.congr_hom (congr_app (congr_app (r.naturality φ) j) i) x)

end UTrans

end BraidedDualizability.BrTensModel.Small
