import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedSlices
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.LabelFamily
import Canon.TangleGeneral.Slices.Proofs.RegularBase
import Canon.TangleGeneral.Targets.Proofs.EndTruncation
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Values of theories on labelled configurations with intervals of time

Labelled configurations with intervals of time are weakly equivalent to labelled configurations,
read in one more direction.  So the maps out of them which are constant on the empty ones are, by
restriction to the cell with all labels, the families of maps out of the cell constant on its
boundary.  The restriction is along one map of diagrams, so it is strictly natural in the labels.

## Main definitions

* `TangleGeneral.DimensionOne.timedPointFamily a`: the points with all labels, with the intervals
  of the framed point.
* `TangleGeneral.DimensionOne.timedValues a x`: the values at these points.

## Main results

* `TangleGeneral.DimensionOne.timedBoundary_timedEmpty`: the points are empty on the boundary.
* `TangleGeneral.DimensionOne.isWeakEquivalence_timedValues`: the values are a weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherBord HigherTangle HigherCat
open TangleGeneral.Slices (forgetTime pointTime timeIntervals isWeakEquivalence_timeIntervals)
open TangleGeneral.Labels (LabelledSimplex emptyLabelled pointFamilyMap pointFamilyBase
  cellBoundary_pointFamilyMap evPointFamily)
open TangleGeneral.DimensionZero (apply_eq_basePoint)
open TangleGeneral.Local (Diagram tensorFst)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

variable (k) in
/-- The intervals of the points with all labels on the boundary of the cell. -/
def timedBoundary (S : SSet.{0}) :
    representableBoundary.{0} (cellIndex (k + (0 + 1)) k) ⋙ tensorRight S ⟶ IntN (k + (0 + 1)) :=
  Functor.whiskerRight (boundaryForget (Nat.le_add_right k 0)).inv (tensorRight S) ≫
    Functor.whiskerLeft (forgetTime k 0) (pointFamilyBase (e := k) (n := 0) S) ≫ timeIntervals k 0

/-- **The points with all labels and the intervals of the framed point.** -/
def timedPointFamily :
    representable.{0} (cellIndex (k + (0 + 1)) k) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P) ⟶ timedLabelled a :=
  Functor.whiskerRight (cellForget (Nat.le_add_right k 0)).inv (tensorRight _) ≫
    Functor.whiskerLeft (forgetTime k 0)
      (pointFamilyMap a (.id P) (apply_eq_basePoint a)) ≫ withPointTime a

/-- The boundary of the cell read in one more direction, with parameters. -/
theorem boundaryForget_cellForget_tensor (S : SSet.{0}) :
    Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k)) (tensorRight S) ≫
        Functor.whiskerRight (cellForget.{0} (Nat.le_add_right k 0)).inv (tensorRight S) =
      Functor.whiskerRight (boundaryForget.{0} (Nat.le_add_right k 0)).inv (tensorRight S) ≫
        extendHom (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
          (tensorRight S)) := by
  have h : representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k) ≫
      (cellForget (Nat.le_add_right k 0)).inv =
      (boundaryForget (Nat.le_add_right k 0)).inv ≫
        extendHom (representableBoundaryι.{0} (cellIndex (k + 0) k)) := by
    rw [Iso.comp_inv_eq, Category.assoc, cellForget_comm, Iso.inv_hom_id_assoc]
  rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]
  rfl

/-- **The points are empty on the boundary of the cell.** -/
theorem timedBoundary_timedEmpty :
    Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k))
        (tensorRight _) ≫ timedPointFamily a =
      timedBoundary k (ContinuousMap.yonedaPresheaf extSimplexTop P) ≫ timedEmpty a := by
  rw [timedPointFamily, timedBoundary, ← Category.assoc, boundaryForget_cellForget_tensor]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← emptyLabelled_withPointTime, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact congrArg (Functor.whiskerLeft (forgetTime k 0))
    (cellBoundary_pointFamilyMap a (.id P) (apply_eq_basePoint a))

variable (C : NUpleSimplicialSpace.{0} (k + (0 + 1))) (x : C.Obj)

/-- **The values at the points with all labels**: restriction of the maps constant on the empty
configurations to families of maps out of the cell constant on its boundary. -/
def timedValues : constFibre (timedEmpty a) x ⟶
    (ihom (ContinuousMap.yonedaPresheaf extSimplexTop P)).obj
      (constFibre (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k)) x) :=
  boundaryFamilies (timedBoundary k _) (timedPointFamily a) (timedBoundary_timedEmpty a) x

/-- The points with all labels, empty on the boundary, read in one more direction. -/
theorem extendHom_pointFamilyMap_comm :
    extendHom (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P))) ≫
        extendHom (pointFamilyMap a (.id P) (apply_eq_basePoint a)) =
      extendHom (pointFamilyBase (e := k) (n := 0) _) ≫ extendHom (emptyLabelled a) :=
  congrArg (Functor.whiskerLeft (forgetTime k 0))
    (cellBoundary_pointFamilyMap a (.id P) (apply_eq_basePoint a))

/-- Restriction to the points with all labels, read in one more direction, is a weak
equivalence. -/
theorem isWeakEquivalence_map_extendHom (hC : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    HigherCat.IsWeakEquivalence
      (pointedMapSpace.map _ _ (extendHom_pointFamilyMap_comm a) C x) := by
  have hD : IsNUpleSegal ((NUpleSimplicialSpace.truncation (k + 0) 1).obj C) :=
    fun i d => (TangleGeneral.slice_truncation C i d).symm ▸ hC _ _
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_pointedTranspose _ hK x) ?_
  refine (congrArg HigherCat.IsWeakEquivalence (pointedTranspose_map (C := C) (emptyLabelled a)
    _ _ (cellBoundary_pointFamilyMap a (.id P) (apply_eq_basePoint a)) x)).mpr ?_
  refine (isWeakEquivalence_pointedTranspose _ hK x).comp ?_
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _)
    (DimensionZero.isWeakEquivalence_evPointFamily a _ (truncationBase C x) hD fun _ => hK _)

/-- Restriction of pointed maps to the points with all labels is a weak equivalence. -/
theorem isWeakEquivalence_map_timedPointFamily (hC : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    HigherCat.IsWeakEquivalence (pointedMapSpace.map (timedBoundary k _) (timedPointFamily a)
      (timedBoundary_timedEmpty a) C x) := by
  have h₀ := Local.isWeakEquivalence_pointedMap (timeIntervals k 0) (withPointTime a)
    (emptyLabelled_withPointTime a) hK
    (Bridge.isWeakEquivalence_precomp isWeakEquivalence_timeIntervals hK)
    (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_withPointTime a) hK) x
  have h₁ := Local.isWeakEquivalence_pointedMap _ _
    (boundaryForget_cellForget_tensor (k := k) (ContinuousMap.yonedaPresheaf extSimplexTop P)) hK
      (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hK)
      (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hK) x
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    ((h₀.comp (isWeakEquivalence_map_extendHom a C x hC hK)).comp h₁)
  refine (congrArg (· ≫ _) (pointedMapSpace.map_comp ..)).trans ?_
  exact pointedMapSpace.map_comp ..

/-- **The values at the points with all labels are a weak equivalence.** -/
theorem isWeakEquivalence_timedValues (hC : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    HigherCat.IsWeakEquivalence (timedValues a C x) := by
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  have : Mono (Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k))
      (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P))) :=
    Local.mono_whiskerRight _ _
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_toPointedMapSpace x hK _) ?_
  rw [constFibreMap_toPointedMapSpace]
  exact (isWeakEquivalence_toPointedMapSpace x hK _).comp
    (isWeakEquivalence_map_timedPointFamily a C x hC hK)

end TangleGeneral.DimensionOne
