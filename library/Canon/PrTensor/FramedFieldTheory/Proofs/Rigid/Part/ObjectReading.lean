/-
The points of the objects of a diagram over the pointed space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ObjectPairings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.DualClasses

/-!
# Points of the objects

For a map to the pointed space which is surjective on objects at `⟨1⟩`, every object of the
sub-4-category frames the vertex of an object, and the vertex of the unit object is invertible.

* `BraidedDualizability.RigidField.exists_objectFrame_of_objMap`: the frames.
* `BraidedDualizability.RigidField.isInvertible_unitArr_unit`: the point of the unit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (line lineMap hoPointsMap)
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ι : D ⟶ pointed P hP R)

/-- Every point is that of an object, up to paths. -/
theorem exists_objectNew_of_objMap
    (h : ∀ y : ((pointed P hP R).obj (1 : ℕ)).Obj,
      ∃ a : (D.obj (1 : ℕ)).Obj, objMap (ι.app (1 : ℕ)) a = y)
    (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    ∃ b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk (objectNew (pointSpaceTarget P hP R) ι b) = SSet.π₀.mk q := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  obtain ⟨c, hc⟩ := (isWeakEquivalence_lineMark (pointSpaceTarget P hP R)
    ((1 : ℕ) : SegalGamma)).bijective_mapπ₀.2 (SSet.π₀.mk q)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨b, rfl⟩ := exists_lineMap_eq ι h x
  exact ⟨b, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

/-- **Every object of the sub-4-category frames an object.** -/
theorem exists_objectFrame_of_objMap
    (h : ∀ y : ((pointed P hP R).obj (1 : ℕ)).Obj,
      ∃ a : (D.obj (1 : ℕ)).Obj, objMap (ι.app (1 : ℕ)) a = y)
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z) (X : R.Obj) :
    ∃ (b : ((line D (1 : ℕ)) _⦋0⦌) _⦋0⦌)
      (f : PointFrame P (markedComparison P.complete) R (unitArr P hP (objectVertex ι b))),
      f.obj = labelIndex P X := by
  obtain ⟨z, v, ⟨hv⟩⟩ := exists_framed_vertex P hP X
  have hz : IsPointAt P hP R z :=
    isPointAt_one hprod ⟨{ obj := labelIndex P X, mem := X.2, equiv := v, iso := hv }⟩
  obtain ⟨b, hb⟩ := exists_objectNew_of_objMap ι h (pointVertex P hP R z hz)
  have hq : ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (pointVertex P hP R z hz) = z :=
    componentsFunctorι_componentsVertex (map_mem_pointSet P hP R) z _
  obtain ⟨v', ⟨hv'⟩⟩ := exists_frame_of_π₀_eq ((congrArg SSet.π₀.mk hq).symm.trans
    (π₀_mk_app_eq ((pointSpaceι P hP R).app (1 : ℕ)) hb.symm)) v hv
  exact ⟨b, ⟨labelIndex P X, X.2, v', hv'⟩, rfl⟩

/-- **The vertex of the unit object is invertible.** -/
theorem isInvertible_unitArr_unit (hD : IsSymmetricMonoidal D) :
    IsInvertible (a := labelObj P (markedComparison P.complete)
        (vectObj P (markedComparison P.complete)))
      (unitArr P hP (objectVertex ι (segalDiagram_hoPointsDiagram hD).unitObj.point)) := by
  let b := (segalDiagram_hoPointsDiagram hD).unitObj.point
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  have hu : IsIso (pointOf hD ι b) := by
    rw [pointOf_unit hD ι]
    exact Iso.isIso_hom _
  let F := hoPointsFunctor P.monoidal 1
  let g := markedClass (P.monoidal.2 (1 : ℕ)) rfl (markedObj_objectEnd ι b)
    (unitArr P hP (objectVertex ι b))
  have hg : g = eqToHom (congrArg hoCat.mk hP.1) ≫ objectPointClass ι b :=
    (eqToHom_comp_markedClass (P.monoidal.2 (1 : ℕ)) hP.1 (hx := rfl)
      (hy := markedObj_objectEnd ι b) rfl
      (f := pointArr (P.monoidal.2 (1 : ℕ)).1.1 (objectVertex ι b))
      (f' := unitArr P hP (objectVertex ι b)) rfl).symm
  have hp : IsIso (F.map (objectPointClass ι b)) := by
    have h₁ : IsIso (objectPoint hD ι b) :=
      IsIso.of_isIso_comp_left (FramedPointing.Pointings.unitOne (unitPoint P e)).hom _
    have h₂ := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h₁
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h₂
  have hc := isIso_of_reflects_iso (objectPointClass ι b) F
  have : IsIso g := by
    rw [hg]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (eqToIso (congrArg hoCat.mk hP.1)).isIso_hom hc
  obtain ⟨m, hm⟩ := exists_markedClass (P.monoidal.2 (1 : ℕ)) (markedObj_objectEnd ι b) rfl (inv g)
  obtain ⟨η⟩ := nonempty_iso_of_markedClass_eq (P.monoidal.2 (1 : ℕ))
    (f := unitArr P hP (objectVertex ι b) ≫ m) (f' := 𝟙 _) rfl rfl
    ((markedClass_comp (P.monoidal.2 (1 : ℕ)) rfl (markedObj_objectEnd ι b) rfl _ m).trans
      ((congrArg (g ≫ ·) hm).trans ((IsIso.hom_inv_id g).trans (markedClass_id _ rfl).symm)))
  obtain ⟨ε⟩ := nonempty_iso_of_markedClass_eq (P.monoidal.2 (1 : ℕ))
    (f := m ≫ unitArr P hP (objectVertex ι b)) (f' := 𝟙 _) (markedObj_objectEnd ι b)
    (markedObj_objectEnd ι b)
    ((markedClass_comp (P.monoidal.2 (1 : ℕ)) (markedObj_objectEnd ι b) rfl
        (markedObj_objectEnd ι b) m _).trans
      ((congrArg (· ≫ g) hm).trans ((IsIso.inv_hom_id g).trans (markedClass_id _ _).symm)))
  exact ⟨m, ⟨η.symm⟩, ⟨ε⟩⟩

end BraidedDualizability.RigidField

end
