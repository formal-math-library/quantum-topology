import Canon.TangleGeneral.Descent.Proofs.MapSpaceCommute
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.TangleGeneral.Assembly.Proofs.RegularOrigin
import Canon.TangleGeneral.Assembly.Proofs.StepLabels
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint

/-!
# The theories at the label of the origin are the maps out of the cell

Maps into an injectively fibrant diagram constant at an object on a base are pointed maps.  So
when evaluation at the origin is a weak equivalence in the dimension of the slices, the theories
at the label of the origin are, by their value at the point, the maps out of the cell one
direction up which are constant on its boundary.

## Main results

* `TangleGeneral.isWeakEquivalence_basedTheoriesMap`: restrictions of based theories are weak
  equivalences when those of pointed maps are.
* `TangleGeneral.isWeakEquivalence_regularToCell`: the value at the point is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherTangle
open Canon (mapSpace)
open TangleGeneral.Slices (basedTheories constPoint_eq_const adjointIso_inv_ofHom_constAt)
open TangleGeneral.DimensionOne (constFibre constFibreMap constFibreMap_ι)

noncomputable section

namespace TangleGeneral

section Based

variable {N : ℕ} {Z : Local.Diagram N} (z : NUpleSimplicialSpace.Obj Z)
  {A₀ A B₀ B : Local.Diagram N} {g : A₀ ⟶ A} {g' : B₀ ⟶ B}

/-- Based theories in the replacement of their target. -/
def basedToConst (g : A₀ ⟶ A) : basedTheories g Z z ⟶ constFibre (C := Z) g z :=
  pullback.map _ _ _ _ (mapSpace.postcomp A (Canon.InjectiveReplacement.unit Z)) (𝟙 Δ[0])
    (mapSpace.postcomp A₀ (Canon.InjectiveReplacement.unit Z)) (mapSpace_precomp_postcomp g _)
    (by
      rw [Category.id_comp, constPoint_eq_const, SSet.const_comp, mapSpace.postcomp_ofHom,
        constAt_comp])

/-- They are weakly equivalent when the target is injectively fibrant. -/
theorem isWeakEquivalence_basedToConst (hZ : Canon.IsInjectivelyFibrant Z) (g : A₀ ⟶ A) [Mono g] :
    Canon.IsWeakEquivalence (basedToConst z g) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant
    (fun d ↦ Canon.IsInjectivelyFibrant.kanComplex_obj hZ d)
  have := mapSpace.fibration_precomp g hZ
  have := mapSpace.fibration_precomp g hR
  have := mapSpace.kanComplex (X := A₀) hZ
  have := mapSpace.kanComplex (X := A₀) hR
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  unfold basedToConst
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z) hZ hR A)
    (.of_isIso (𝟙 Δ[0]))
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z) hZ hR A₀)

/-- Restriction of based theories along maps under the bases. -/
def basedTheoriesMap (a : B₀ ⟶ A₀) (f : B ⟶ A) (w : g' ≫ f = a ≫ g) :
    basedTheories g Z z ⟶ basedTheories g' Z z :=
  pullback.map _ _ _ _ (mapSpace.precomp f Z) (𝟙 Δ[0]) (mapSpace.precomp a Z)
    (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, w])
    (by rw [Category.id_comp, SSet.const_comp, mapSpace.precomp_ofHom,
      NUpleSimplicialSpace.comp_constAt])

/-- **Restriction of based theories is a weak equivalence when that of pointed maps is.** -/
theorem isWeakEquivalence_basedTheoriesMap (hZ : Canon.IsInjectivelyFibrant Z) [Mono g] [Mono g']
    (a : B₀ ⟶ A₀) (f : B ⟶ A) (w : g' ≫ f = a ≫ g)
    (h : HigherCat.IsWeakEquivalence (pointedMapSpace.map a f w Z z)) :
    Canon.IsWeakEquivalence (basedTheoriesMap z a f w) := by
  have hK : ∀ d, SSet.KanComplex (Z.obj d) := fun d ↦
    Canon.IsInjectivelyFibrant.kanComplex_obj hZ d
  have e : basedTheoriesMap z a f w ≫ basedToConst z g' =
      basedToConst z g ≫ constFibreMap a f w z := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [basedTheoriesMap, basedToConst, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, constFibreMap_ι, mapSpace_precomp_postcomp]
  have h₁ := DimensionOne.isWeakEquivalence_toPointedMapSpace (x := z) hK g
  have h₂ := DimensionOne.isWeakEquivalence_toPointedMapSpace (x := z) hK g'
  have hc : Canon.IsWeakEquivalence (constFibreMap a f w z) := by
    rw [Bridge.isWeakEquivalence_iff]
    refine h₂.of_comp_right ?_
    rw [DimensionOne.constFibreMap_toPointedMapSpace]
    exact h₁.comp h
  exact (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_basedToConst z hZ g')).1
    (e ▸ (isWeakEquivalence_basedToConst z hZ g).comp hc)

end Based

variable {k n : ℕ} (C : Local.Diagram (k + n + 1)) (x : NUpleSimplicialSpace.Obj C)

/-- Maps out of the cell in the truncation, constant on the boundary, are those out of the cell
one direction up. -/
def cellTransfer : basedTheories (representableBoundaryι.{0} (cellIndex (k + n) k))
      ((appendZeroFunctor (k + n) 1).op ⋙ Canon.InjectiveReplacement.obj C)
      (truncationBase (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x)) ⟶
    constFibre (C := C) (representableBoundaryι.{0} (cellIndex (k + n + 1) k)) x :=
  pullback.map _ _ _ _
    ((mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ _).hom ≫
      mapSpace.precomp (cellForget (Nat.le_add_right k n)).inv _)
    (𝟙 Δ[0])
    ((mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ _).hom ≫
      mapSpace.precomp (boundaryForget (Nat.le_add_right k n)).inv _)
    (by
      rw [← Category.assoc, adjointIso_hom_precomp, Category.assoc, Category.assoc,
        ← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
      congr 2)
    (by
      rw [Category.id_comp, constPoint_eq_const, ← Category.assoc, SSet.const_comp]
      erw [← adjointIso_inv_ofHom_constAt]
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, SSet.const_comp]
      exact congrArg SSet.const ((mapSpace.precomp_ofHom _ _).trans
        (congrArg mapSpace.ofHom (NUpleSimplicialSpace.comp_constAt _ _))))

/-- **The value at the point is a weak equivalence** when evaluation at the origin is one in the
dimension of the slices. -/
theorem isWeakEquivalence_regularToCell (h : EvOriginEquivalence k n)
    (hC : IsTangleTarget k (Canon.InjectiveReplacement.obj C))
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (regularToCell C x) := by
  have hZ : Canon.IsInjectivelyFibrant
      ((appendZeroFunctor (k + n) 1).op ⋙ Canon.InjectiveReplacement.obj C) :=
    Canon.IsInjectivelyFibrant.of_adjunction
      ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0})
      (Canon.InjectiveReplacement.isInjectivelyFibrant hK)
  have e : regularToCell C x = basedTheoriesMap
      (Z := (appendZeroFunctor (k + n) 1).op ⋙ Canon.InjectiveReplacement.obj C)
      (truncationBase (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x))
      (g := Labels.emptyLabelled (Labels.pathStart (originPlanes k n)))
      (representableBoundaryι (cellIndex (k + n) k) ≫ representable.desc (Tang.pointIntervals k n))
      (Labels.labelledPointMap _ (originPath k n) pathStart_originPath)
      (Labels.cellBoundary_labelledPointMap _ _) ≫ cellTransfer C x := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [regularToCell, basedTheoriesMap, cellTransfer, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
  have hp : ∀ {A B : Local.Diagram (k + n + 1)} (i : A ≅ B) (Z : Local.Diagram (k + n + 1)),
      IsIso (mapSpace.precomp i.inv Z) := fun i Z ↦ ⟨mapSpace.precomp i.hom Z,
    by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id],
    by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id]⟩
  have := hp (cellForget (Nat.le_add_right k n)) (Canon.InjectiveReplacement.obj C)
  have := hp (boundaryForget (Nat.le_add_right k n)) (Canon.InjectiveReplacement.obj C)
  have ht : IsIso (cellTransfer C x) := by
    unfold cellTransfer
    infer_instance
  rw [e]
  exact (isWeakEquivalence_basedTheoriesMap _ hZ _ _ _
    (h.isWeakEquivalence_evLabel_truncation (C := Canon.InjectiveReplacement.obj C) hC
      (π := originPlanes k n) (originPath k n) pathStart_originPath
      (imageObj (Canon.InjectiveReplacement.unit C) x))).comp (.of_isIso _)

end TangleGeneral
