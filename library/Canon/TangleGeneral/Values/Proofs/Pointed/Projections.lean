import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.Sides

/-!
# The two projections of based universal caps

A based universal cap has two short edges on its top, each constant at the base object at both
ends.  When universal caps are determined by their sides with one short edge, and exist over all
based ones, taking either edge is a weak equivalence from the based universal caps to the based
edges.  For tangles this is the value of the space of germs of a cap at an aligned parameter.

## Main definitions

* `TangleGeneral.Values.basedUniversalCaps`: the based universal caps of a plane.
* `TangleGeneral.Values.capLeftEdge`, `capRightEdge`: their two short edges.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capLeftEdge`, `isWeakEquivalence_capRightEdge`: **both
  projections are weak equivalences.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismGeneral.Values (componentsImage)
open CobordismLow (Local.cornerLeft Local.pairCorner)
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace TangleGeneral.Values

section Generic

variable {N : ℕ} {K : Fin N → SimplexCategory} {J : (Fin N → SimplexCategory)ᵒᵖ}
  {b s t : Faces K} (Y : Local.Diagram N) (y : NUpleSimplicialSpace.Obj Y)

/-- Chosen maps out of a shape which are constant at an object on a smaller one. -/
abbrev basedClassMaps (hbt : b ≤ t) (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y))) :
    SSet.{0} :=
  pullback ((componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap hbt) Y)
    (SSet.const (constVertex (shape b).toDiagram y) : Δ[0] ⟶ _)

/-- The value of a based map of chosen components at a face. -/
abbrev basedClassFace (hbt : b ≤ t) (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y)))
    (f : op K ⟶ J) (h : labelledFace f ∈ t) :
    basedClassMaps Y y hbt S ⟶ basedFace Y y b f h :=
  pullback.map _ _ _ _ ((componentsSubcomplex _ S).ι ≫ mapSpace.precomp (faceMap f h) Y) (𝟙 _)
    (mapSpace.precomp (faceTraceMap b f h) Y)
    (by
      rw [Category.assoc, Category.assoc, ← Canon.mapSpace.precomp_comp,
        ← Canon.mapSpace.precomp_comp]
      rfl)
    (by rw [SSet.const_comp, precomp_constVertex, Category.id_comp])

variable {Y y}

/-- **The value at a further face is a weak equivalence** from the based maps of chosen components,
when these are determined by the shape with this face, and exist over every based one. -/
theorem isWeakEquivalence_basedClassFace (hY : Canon.IsInjectivelyFibrant Y) (hbs : b ≤ s)
    (hst : s ≤ t) (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y))) (f : op K ⟶ J)
    (h : labelledFace f ∈ s) (hiso : IsIso (basedFaceEval Y y hbs f h))
    (hS : Canon.IsWeakEquivalence (componentsImage (mapSpace.precomp (shapeMap hst) Y) S))
    (hex : ∀ o : (mapSpace (shape s).toDiagram Y) _⦋0⦌,
      (mapSpace.precomp (shapeMap hbs) Y).app (op ⦋0⦌) o = constVertex (shape b).toDiagram y →
        SSet.π₀.mk o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap hst) Y) '' S) :
    Canon.IsWeakEquivalence (basedClassFace Y y (hbs.trans hst) S f (hst h)) := by
  have e : (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap (hbs.trans hst)) Y =
      (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap hst) Y ≫
        mapSpace.precomp (shapeMap hbs) Y := by
    rw [← Canon.mapSpace.precomp_comp]
    rfl
  have h₁ : basedFaceEval Y y hbs f h ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (faceMap f h) Y := pullback.lift_fst _ _ _
  have h₁' : basedFaceEval Y y hbs f h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ :=
    pullback.lift_snd _ _ _
  have h₂ : basedCapSide Y y hbs hst S ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap hst) Y := pullback.lift_fst _ _ _
  have h₂' : basedCapSide Y y hbs hst S ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ :=
    pullback.lift_snd _ _ _
  let i := pullback.congrHom e (rfl : (SSet.const (constVertex (shape b).toDiagram y) :
    Δ[0] ⟶ _) = _)
  have h₃ : i.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 _ := pullback.lift_fst _ _ _
  have h₃' : i.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 _ := pullback.lift_snd _ _ _
  rw [show basedClassFace Y y (hbs.trans hst) S f (hst h) =
    i.hom ≫ basedCapSide Y y hbs hst S ≫ basedFaceEval Y y hbs f h from pullback.hom_ext
      (by
        erw [Category.assoc, Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]
        rw [← Canon.mapSpace.precomp_comp]
        exact pullback.lift_fst _ _ _)
      (by
        erw [Category.assoc, Category.assoc, h₁', reassoc_of% h₂', reassoc_of% h₃']
        exact (pullback.lift_snd _ _ _).trans (Category.comp_id _))]
  exact (Canon.IsWeakEquivalence.of_isIso i.hom).comp
    ((isWeakEquivalence_basedCapSide hY hbs hst S hS hex).comp
      (@Canon.IsWeakEquivalence.of_isIso _ _ _ hiso))

end Generic

/-- The base is part of the corner. -/
theorem cornerBase_le_pairCorner : cornerBase ≤ Local.pairCorner :=
  cornerBase_le_left.trans cornerLeft_le_pairCorner

variable {Y : Local.Diagram 2} (hY : IsPlane Y) (y : NUpleSimplicialSpace.Obj Y)

/-- The based universal caps of a plane. -/
abbrev basedUniversalCaps : SSet.{0} :=
  basedClassMaps Y y cornerBase_le_pairCorner (capClasses hY)

/-- The left short edge of a based universal cap. -/
abbrev capLeftEdge :
    basedUniversalCaps hY y ⟶
      basedFace Y y cornerBase _ (cornerLeft_le_pairCorner topEdge_mem_cornerLeft) :=
  basedClassFace Y y cornerBase_le_pairCorner (capClasses hY) _
    (cornerLeft_le_pairCorner topEdge_mem_cornerLeft)

/-- The right short edge of a based universal cap. -/
abbrev capRightEdge :
    basedUniversalCaps hY y ⟶
      basedFace Y y cornerBase _ (cornerRight_le_pairCorner topEdge_mem_cornerRight) :=
  basedClassFace Y y cornerBase_le_pairCorner (capClasses hY) _
    (cornerRight_le_pairCorner topEdge_mem_cornerRight)

/-- **The left projection of based universal caps is a weak equivalence**, when universal caps are
determined by their left sides and exist over all based ones. -/
theorem isWeakEquivalence_capLeftEdge
    (hS : Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) (capClasses hY)))
    (hex : ∀ o : (mapSpace (shape Local.cornerLeft).toDiagram Y) _⦋0⦌,
      (mapSpace.precomp (shapeMap cornerBase_le_left) Y).app (op ⦋0⦌) o =
          constVertex (shape cornerBase).toDiagram y →
        SSet.π₀.mk o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) ''
          capClasses hY) :
    Canon.IsWeakEquivalence (capLeftEdge hY y) :=
  isWeakEquivalence_basedClassFace hY.fibrant cornerBase_le_left cornerLeft_le_pairCorner _ _ _
    (isIso_basedLeftEdge Y y) hS hex

/-- **The right projection of based universal caps is a weak equivalence**, when universal caps
are determined by their right sides and exist over all based ones. -/
theorem isWeakEquivalence_capRightEdge
    (hS : Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap cornerRight_le_pairCorner) Y) (capClasses hY)))
    (hex : ∀ o : (mapSpace (shape cornerRight).toDiagram Y) _⦋0⦌,
      (mapSpace.precomp (shapeMap cornerBase_le_right) Y).app (op ⦋0⦌) o =
          constVertex (shape cornerBase).toDiagram y →
        SSet.π₀.mk o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerRight_le_pairCorner) Y) ''
          capClasses hY) :
    Canon.IsWeakEquivalence (capRightEdge hY y) :=
  isWeakEquivalence_basedClassFace hY.fibrant cornerBase_le_right cornerRight_le_pairCorner _ _ _
    (isIso_basedRightEdge Y y) hS hex

end TangleGeneral.Values
