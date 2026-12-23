import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Local.Proofs.Pointed
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Stages

/-!
# Theories on coloured configurations

A pointed map out of the configurations of points with colours in a space `X`, into a Segal
space with Kan levels, is a family of `d`-endomorphisms of the base object parametrised by the
singular simplices of `X`: the values at the configurations of one point at the origin.

## Main definitions

* `TangleGeneral.DimensionZero.emptyColoured X d`: the empty configurations.
* `TangleGeneral.DimensionZero.colouredPointMap X d`: the point at the origin with each colour.
* `TangleGeneral.DimensionZero.evColours X C x`: evaluation at these points.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_evColours`: theories are families of values.
* `TangleGeneral.DimensionZero.evColours_evVertex`: the value at a colour.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  HigherCat
open TangleGeneral.Local
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable (X : Type) [TopologicalSpace X] (d : ℕ)

/-- The empty configuration in every level and degree. -/
def emptyColoured : pointDiagram d ⟶ coloured X d where
  app K :=
    { app := fun L => ↾fun _ => Coloured.empty X K.unop L.unop.len
      naturality := fun L L' f => by
        ext
        refine (Coloured.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)).symm
        obtain ⟨c, hc, -⟩ := Coloured.mem_pull.1 hb
        exact Finset.notMem_empty _ hc }
  naturality K K' g := by
    ext L
    refine (Coloured.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)).symm
    obtain ⟨c, hc, -⟩ := Coloured.mem_reindex.1 hb
    exact Finset.notMem_empty _ hc

/-- The empty configurations have no points. -/
theorem mem_emptyColoured {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((pointDiagram d).obj K).obj L) :
    (colouredFewSub X d 0).Mem (((emptyColoured X d).app K).app L z) :=
  (mem_colouredFewSub_zero _).2 rfl

/-- The configurations without points are a point. -/
instance isIso_lift_emptyColoured :
    IsIso (Sub.lift (emptyColoured X d) (colouredFewSub X d 0) (mem_emptyColoured X d)) :=
  Sub.isIso_lift _ _ _ (fun _ => rfl)
    (fun z hz => ⟨PUnit.unit, (Coloured.ext ((mem_colouredFewSub_zero z).1 hz)).symm⟩)

/-- The point at the origin with each colour, in the cells of the configurations. -/
def colouredPointMap :
    representable.{0} (cellIndex d d) ⋙ tensorRight (colourSpace X) ⟶ coloured X d :=
  cellColours X d ≫ cellTimesMap X d

/-- The boundary of the cell times the coloured curves, in the part that gives no point. -/
def boundaryTimes :
    representableBoundary.{0} (cellIndex d d) ⋙ tensorRight (curveSpace d ⊗ colourSpace X) ⟶
      (Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).toDiagram :=
  Sub.lift (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex d d))
      (tensorRight (curveSpace d ⊗ colourSpace X))) _
    fun z => (mem_preimage_cellTimesMap_iff_boundary _ _).2 z.1.2

/-- The part of the cell times the coloured curves that gives no point is the boundary times
the coloured curves. -/
instance isIso_boundaryTimes : IsIso (boundaryTimes X d) :=
  Sub.isIso_lift (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex d d))
      (tensorRight (curveSpace d ⊗ colourSpace X))) _
    (fun z => (mem_preimage_cellTimesMap_iff_boundary _ _).2 z.1.2)
    (fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    (fun z hz => ⟨(⟨z.1, (mem_preimage_cellTimesMap_iff_boundary _ _).1 hz⟩, z.2), rfl⟩)

/-- The boundary of the cell times the colours, at the origin of the curves. -/
def boundaryColours :
    representableBoundary.{0} (cellIndex d d) ⋙ tensorRight (colourSpace X) ⟶
      (Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).toDiagram :=
  Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (originLift d (colourSpace X))) ≫
    boundaryTimes X d

/-- The origin suffices on the boundary. -/
theorem isWeakEquivalence_boundaryColours_app (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((boundaryColours X d).app K) :=
  ((isWeakEquivalence_originLift d (colourSpace X)).tensor_left _).comp
    (isWeakEquivalence_of_isIso ((boundaryTimes X d).app K))

/-- The boundary at the origin is the boundary. -/
theorem boundaryColours_ι :
    boundaryColours X d ≫ (Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).ι =
      Functor.whiskerRight (representableBoundaryι.{0} (cellIndex d d))
        (tensorRight (colourSpace X)) ≫ cellColours X d := by
  rw [boundaryColours, Category.assoc]
  ext K : 2
  exact whisker_exchange _ _

/-- Maps into a point are equal. -/
theorem toPointDiagram_unique {F : Local.Diagram d} (f g : F ⟶ pointDiagram d) : f = g :=
  NatTrans.ext (funext fun _ => toUnit_unique _ _)

/-- The coloured points are empty on the boundary of the cell. -/
theorem boundary_colouredPointMap :
    Functor.whiskerRight (representableBoundaryι.{0} (cellIndex d d))
        (tensorRight (colourSpace X)) ≫ colouredPointMap X d =
      toPointDiagram _ ≫ emptyColoured X d := by
  rw [colouredPointMap, ← Category.assoc, ← boundaryColours_ι, Category.assoc,
    ← Sub.lift_ι ((Sub.preimage (cellTimesMap X d) (colouredFewSub X d 0)).ι ≫ cellTimesMap X d)
      (colouredFewSub X d 0) fun z => z.2, ← Category.assoc,
    ← Sub.lift_ι (emptyColoured X d) (colouredFewSub X d 0) (mem_emptyColoured X d),
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [← IsIso.comp_inv_eq]
  exact toPointDiagram_unique _ _ _

variable {d}
variable (C : NUpleSimplicialSpace.{0} d) (x : C.Obj)

/-- Evaluation of theories at the points with each colour. -/
def evColours : pointedMapSpace (emptyColoured X d) C x ⟶
    (ihom (colourSpace X)).obj (kEnd d C x) :=
  pointedMapSpace.map (toPointDiagram _) (colouredPointMap X d) (boundary_colouredPointMap X d)
      C x ≫
    (pointedTensorIso C x (representableBoundaryι.{0} (cellIndex d d)) (colourSpace X)).hom

/-- The point at the origin with a given colour restricts to the empty configuration. -/
theorem boundary_insertAt_colouredPointMap (u : (colourSpace X) _⦋0⦌) :
    representableBoundaryι.{0} (cellIndex d d) ≫
        insertAt (representable.{0} (cellIndex d d)) u ≫ colouredPointMap X d =
      toPointDiagram _ ≫ emptyColoured X d := by
  rw [← Category.assoc, ← Local.whiskerRight_insertAt, Category.assoc, boundary_colouredPointMap,
    ← Category.assoc]
  exact congrArg (· ≫ _) (toPointDiagram_unique _ _ _)

/-- **The value at a colour is restriction to the point at the origin with that colour.** -/
theorem evColours_evVertex (u : (colourSpace X) _⦋0⦌) :
    evColours X C x ≫ evVertex u (kEnd d C x) =
      pointedMapSpace.map (toPointDiagram _)
        (insertAt (representable.{0} (cellIndex d d)) u ≫ colouredPointMap X d)
        (boundary_insertAt_colouredPointMap X u) C x := by
  rw [evColours, Category.assoc, Local.pointedTensorIso_hom_evVertex, pointedMapSpace.map_comp]
  congr 1

/-- **Theories on coloured configurations are families of values at the point.** For a Segal
space with Kan levels, evaluation at the points with each colour is a weak equivalence from the
pointed maps out of the coloured configurations to the families of `d`-endomorphisms of the base
object parametrised by the colours. -/
theorem isWeakEquivalence_evColours (hS : IsNUpleSegal C) (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (evColours X C x) := by
  refine HigherCat.IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  let e₀ := Sub.lift (emptyColoured X d) (colouredFewSub X d 0) (mem_emptyColoured X d)
  let j₁ := Sub.homOfLE (colouredFewSub_zero_le (X := X) (d := d))
  have w₁ : (e₀ ≫ j₁) ≫ (colouredFewSub X d 1).ι = emptyColoured X d := rfl
  have h₁ := (isLocal_colouredFewSub_ι X d).isWeakEquivalence_pointedPrecomp w₁ hK hS x
  have w₂ : j₁ ≫ 𝟙 _ = inv e₀ ≫ e₀ ≫ j₁ := by simp
  have h₂ := Local.isWeakEquivalence_pointedMap (inv e₀) (𝟙 _) w₂ hK
    (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hK)
    (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hK) x
  have sq := isPushout_stageOne (X := X) (d := d)
  have h₃ := Local.isWeakEquivalence_pointedMap_of_isPushout sq hK x
  have h₄ := Local.isWeakEquivalence_pointedMap (boundaryColours X d) (cellColours X d)
    (boundaryColours_ι X d).symm hK
    (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_boundaryColours_app X d) hK)
    (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_cellColours_app X d) hK) x
  convert ((h₁.comp h₂).comp h₃).comp h₄ using 1
  rw [pointedPrecomp, pointedMapSpace.map_comp, pointedMapSpace.map_comp,
    pointedMapSpace.map_comp]
  congr 1

end TangleGeneral.DimensionZero
