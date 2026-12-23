import Canon.TangleGeneral.Smoothing.Proofs.FramedLocal
import Canon.TangleGeneral.Smoothing.Proofs.PointsModel

/-!
# Marked curves as continuous families of marked members

At every multi-index the marked curves are weakly equivalent to the continuous families of
members labelled by covectors over the base plane, and those with framed heights to the families
whose members have framed height at every point.  So the curves with framed heights are local in
all marked curves as soon as continuous families deform into such members.

## Main definitions

* `TangleGeneral.Generation.curveModel k K`: the model of continuous marked members.
* `TangleGeneral.Generation.markedToModel k K`, `framedToModel k K`: the comparisons.

## Main results

* `TangleGeneral.Generation.isReadBy_framedCondition`
* `TangleGeneral.Generation.isWeakEquivalence_markedToModel`,
  `isWeakEquivalence_framedToModel`
* `TangleGeneral.Generation.isLocal_framedCurves_ι_of_deformation`
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The continuous families of members labelled by covectors over the base plane, at a
multi-index. -/
abbrev curveModel (k : ℕ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) : FamilyModel :=
  tangModel (markPlane k) fun i ↦ (K.unop i).len

/-- Marked curves as continuous families of marked members. -/
def markedToModel (k : ℕ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (Marked k).obj K ⟶ (curveModel k K).cont :=
  (markedIso k).hom.app K ≫ (toLabelDiagram (markPlane k)).app K

/-- Marked curves are weakly equivalent to the continuous families of marked members. -/
theorem isWeakEquivalence_markedToModel (k : ℕ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (markedToModel k K) :=
  (HigherCat.isWeakEquivalence_of_isIso ((markedIso k).hom.app K)).comp
    (isWeakEquivalence_toLabelDiagram (markPlane k) K)

/-- Framed curves are read by the condition of framed height. -/
theorem isReadBy_framedCondition (k : ℕ) : IsReadBy (framedPoint (k := k)) (framedCondition k) :=
  fun σ ↦ isMarkedFamily_framedCondition_iff σ

/-- Framed curves as continuous families of members with framed height. -/
def framedToModel (k : ℕ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (framedCurves k).toDiagram.obj K ⟶
      (pointwiseSub (curveModel k K) (IsMarkedAt (framedCondition k)) : SSet.{0}) :=
  (pointsSmoothIso isOpen_setOf_framedCondition (isReadBy_framedCondition k) K).hom ≫
    markedRestrict _ _ _ _

/-- Framed curves are weakly equivalent to the families of members with framed height. -/
theorem isWeakEquivalence_framedToModel (k : ℕ) (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (framedToModel k K) :=
  (HigherCat.isWeakEquivalence_of_isIso
      (pointsSmoothIso isOpen_setOf_framedCondition (isReadBy_framedCondition k) K).hom).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_markedRestrict _ _ _ _))

/-- **Framed heights are local** when the continuous families with framed height over the
boundary deform into families of members with framed height. -/
theorem isLocal_framedCurves_ι_of_deformation
    (h : ∀ K {l : ℕ} (v : (curveModel k K).cont _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) →
        IsMarkedAt (framedCondition k) (v.1 s)) →
      ∃ W : Canon.TopologicalSimplex l × unitInterval → (curveModel k K).Member,
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l × unitInterval)),
          (curveModel k K).IsFamily (W ∘ w)) ∧ (∀ s, W (s, 0) = v.1 s) ∧
        (∀ s, IsMarkedAt (framedCondition k) (W (s, 1))) ∧
        ∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) →
          ∀ r, IsMarkedAt (framedCondition k) (W (s, r))) :
    IsLocal (framedCurves k).ι :=
  isLocal_framedCurves_ι_of_models (curveModel k) (fun _ ↦ IsMarkedAt (framedCondition k))
    (markedToModel k) (framedToModel k) (fun _ ↦ rfl) (isWeakEquivalence_framedToModel k)
    (isWeakEquivalence_markedToModel k) h

end TangleGeneral.Generation
