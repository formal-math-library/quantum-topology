import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence

/-!
# Universal caps over adjointable morphisms, without duals

The targets of the tangle hypothesis have adjoints in some dimensions only and no duals of
objects.  So the uniqueness and existence of universal caps are wanted for a symmetric monoidal
complete 2-fold Segal space in which only the morphism under the cap is known to be adjointable.

## Main definitions

* `TangleGeneral.Values.adjointableCapClasses`: the components of universal caps on adjointable
  morphisms.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_adjointableCapClasses`: they are determined by their left
  sides.
* `TangleGeneral.Values.mk_mem_image_adjointableCapClasses`: every adjointable morphism with idle
  bottom is under one.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismLow.Local CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace TangleGeneral.Values

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The components of maps out of the corner with a universal cap whose short edge on the top is
adjointable. -/
def adjointableCapClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (Local.part Local.pairCorner).toDiagram (Local.model C))) :=
  {c | ∃ o, SSet.π₀.mk o = c ∧ IsUnitCorner o (isSymmetricMonoidalComplete_curry_model hC) ∧
    IsAdjointable (diagramCells (Local.model C))
      (edgeOf (diagramCells (Local.model C)) (cornerTop o) 0 1)}

/-- The component of the short edge on the top only depends on the component of the cap. -/
theorem π₀_mk_cornerShortEdge {Z : Local.Diagram 2}
    {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (edgeOf (diagramCells Z) (cornerTop y) 0 1) =
      SSet.π₀.mk (edgeOf (diagramCells Z) (cornerTop y') 0 1) := by
  let g : mapSpace (Local.part Local.pairCorner).toDiagram Z ⟶ ((diagramCells Z) _⦋1⦌) _⦋0⦌ :=
    valueMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) ≫
      ((diagramCells Z).map
        (SimplexCategory.mkOfLe (0 : Fin 3) ((0 : Fin 3) ⊔ 1) le_sup_left).op).app (op ⦋0⦌)
  have key : ∀ z, edgeOf (diagramCells Z) (cornerTop z) 0 1 = g.app (op ⦋0⦌) z := fun z =>
    congrArg (fun t => (((diagramCells Z).map
      (SimplexCategory.mkOfLe (0 : Fin 3) ((0 : Fin 3) ⊔ 1) le_sup_left).op).app
        (op ⦋0⦌)).app (op ⦋0⦌) t) (valueMap_app _ _ _ z).symm
  rw [key, key, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

/-- The restriction of caps to their left sides. -/
noncomputable abbrev capLeftMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le))))
    (Local.model C)

/-- **Uniqueness.**  Restriction to the left sides is a weak equivalence from the components of
universal caps on adjointable morphisms onto their image. -/
theorem isWeakEquivalence_adjointableCapClasses (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (capLeftMap C) '' adjointableCapClasses hC)
      ((componentsSubcomplex _ (adjointableCapClasses hC)).ι ≫ capLeftMap C)
      fun z ↦ ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have := Local.kanComplex_mapSpace_model hT (Local.part Local.cornerLeft).toDiagram
  have := Canon.mapSpace.fibration_precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans (Local.cornerSides_le.trans Local.cornerBoundary_le)))) hF
  have hunit : ∀ y, SSet.π₀.mk y ∈ adjointableCapClasses hC →
      IsUnitCorner y (isSymmetricMonoidalComplete_curry_model hC) ∧
        IsAdjointable (diagramCells (Local.model C))
          (edgeOf (diagramCells (Local.model C)) (cornerTop y) 0 1) :=
    fun y ⟨o, e, hy, ha⟩ ↦ ⟨hy.of_π₀_eq hF e, ha.congr (π₀_mk_cornerShortEdge e)⟩
  exact DimensionOne.isWeakEquivalence_componentsLift_of_isHomotopic _ _ fun o _ f u₀ h₀ hf ↦
    isHomotopic_const_of_forall_isUnitCorner hF (isSymmetricMonoidalComplete_curry_model hC) o f u₀
      (hunit _ h₀).1 (hunit _ h₀).2 fun k ↦ (hunit _ (hf k)).1

/-- **Existence.**  Left sides with idle bottom and adjointable short edge are under a universal
cap on an adjointable morphism. -/
theorem mk_mem_image_adjointableCapClasses (hC : IsSymmetricMonoidalComplete C)
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram (Local.model C)) _⦋0⦌)
    {x : levelPoint (diagramCells (Local.model C)) 0}
    (hbottom : SSet.π₀.mk (leftBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (diagramCells (Local.model C)) (leftEdge o)) :
    SSet.π₀.mk o ∈ SSet.mapπ₀ (capLeftMap C) '' adjointableCapClasses hC := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨y, hy, hu⟩ :=
    exists_isUnitCorner hF (isSymmetricMonoidalComplete_curry_model hC) o hbottom hadj
  refine ⟨SSet.π₀.mk y, ⟨y, rfl, hu, ?_⟩, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy)⟩
  have e : edgeOf (diagramCells (Local.model C)) (cornerTop y) 0 1 = leftEdge o := by
    rw [← hy]
    exact (map_fst_cellValue y _ (h' := pairFace_mem_corner (by decide) (by decide)
      (Or.inr (by decide)))).trans (cellValue_congr y (by decide) rfl)
  exact e ▸ hadj

end TangleGeneral.Values
