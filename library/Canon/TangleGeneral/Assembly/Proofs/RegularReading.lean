import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.PairsFibre
import Canon.TangleGeneral.Descent.Proofs.Restriction
import Canon.TangleGeneral.Slices.Proofs.LabelPaths
import Canon.TangleGeneral.Slices.Proofs.RegularStrict

/-!
# Theories without critical points as sections over their labels

Over an object, theories on the tangles without critical points of the last time are theories on
sliced tangles in the truncation.  A path before a label may be absorbed into it, so these are
theories on the tangles labelled by the paths ending at the planes of the labels, which may be
read as sections over the singular simplices of the labels.

## Main definitions

* `TangleGeneral.truncatedBase C x`: the constant theory on empty tangles in the truncation.
* `TangleGeneral.regularLabelled r C x`: a theory without critical points, read on the labelled
  tangles in the truncation.

## Main results

* `TangleGeneral.isWeakEquivalence_regularLabelled`: it is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherTangle
open Canon (mapSpace)
open TangleGeneral.Slices (labelPlane basedTheories regularFibre absorbPath
  slicedPlane_absorbPath containsBase_regularSub)
open TangleGeneral.DimensionOne (constFibre)

noncomputable section

namespace TangleGeneral

variable (r : ℕ) {e n : ℕ}

section Absorb

variable {Z : Local.Diagram (e + n)} (z : NUpleSimplicialSpace.Obj Z)

/-- Theories on sliced tangles, read on the tangles labelled by paths before the labels. -/
def absorbTheories : basedTheories (Labels.emptyLabelled (labelPlane r e n)) Z z ⟶
    Descent.theories (NUpleSimplicialSpace.constAt _ z) (labelPlane r e n) :=
  pullback.map _ _ _ _
    (mapSpace.precomp (Labels.Labelled.map (absorbPath _ _) (slicedPlane_absorbPath _ _)) Z)
    (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (mapSpace.precomp · Z)
      (Labels.emptyLabelled_map _ (slicedPlane_absorbPath _ _)).symm).trans
        (mapSpace.precomp_comp _ _ _)))
    (by simp)

/-- **Absorbing paths changes no theories**, up to weak equivalence. -/
theorem isWeakEquivalence_absorbTheories (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsWeakEquivalence (absorbTheories r z) := by
  have := mapSpace.fibration_precomp (Labels.emptyLabelled (labelPlane r e n)) hZ
  have := mapSpace.fibration_precomp
    (Labels.emptyLabelled (Labels.pathStart (labelPlane r e n))) hZ
  have := mapSpace.kanComplex (X := HigherBord.IntN (e + n)) hZ
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  unfold absorbTheories
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (Slices.isWeakEquivalence_absorbPath K)) hZ)
    (.of_isIso (𝟙 _)) (.of_isIso (𝟙 _))

end Absorb

variable (C : Local.Diagram (e + n + 1)) (x : NUpleSimplicialSpace.Obj C)

/-- The constant theory on empty tangles at the object, in the truncation of the replacement. -/
abbrev truncatedBase : HigherBord.IntN (e + n) ⟶
    (appendZeroFunctor (e + n) 1).op ⋙ Canon.InjectiveReplacement.obj C :=
  NUpleSimplicialSpace.constAt _ (truncationBase (Canon.InjectiveReplacement.obj C)
    (imageObj (Canon.InjectiveReplacement.unit C) x))

/-- The theory on labelled tangles in the truncation of a theory without critical points. -/
def regularLabelled : constFibre (containsBase_regularSub (r := r) (e := e) (n := n)).lift x ⟶
    Descent.theories (truncatedBase C x) (labelPlane r e n) :=
  regularFibre r C x ≫ absorbTheories r _

/-- It is a weak equivalence. -/
theorem isWeakEquivalence_regularLabelled (hC : ∀ K, SSet.KanComplex (C.obj K)) :
    Canon.IsWeakEquivalence (regularLabelled r C x) :=
  (Slices.isWeakEquivalence_regularFibre hC x).comp (isWeakEquivalence_absorbTheories r _
    (Canon.IsInjectivelyFibrant.of_adjunction
      ((appendInitAdjunction (e + n)).whiskerLeft SSet.{0})
      (Canon.InjectiveReplacement.isInjectivelyFibrant hC)))

end TangleGeneral
