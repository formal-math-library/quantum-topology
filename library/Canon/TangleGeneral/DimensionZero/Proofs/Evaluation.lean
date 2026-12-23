import Canon.TangleGeneral.Assembly.Proofs.OriginModel
import Canon.TangleGeneral.DimensionZero.Proofs.Forget
import Canon.TangleGeneral.DimensionZero.Proofs.Generated
import Canon.TangleGeneral.DimensionZero.Proofs.Stages
import Canon.TangleGeneral.DimensionZero.Proofs.ToLabelled.Pointing

/-!
# Evaluation at the origin for tangles of dimension zero

Labelled configurations are a model of the tangles of dimension zero, and pointed maps out of
them are the endomorphisms of the base.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_evOrigin`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {k : ℕ} {C : NUpleSimplicialSpace.{0} (k + 0)}

/-- Restriction along the map to the point is a weak equivalence on coherent transformations out
of intervals. -/
theorem isWeakEquivalence_precomp_toPointDiagram (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    IsWeakEquivalence (coherentNat.precomp (toPointDiagram (IntN (k + 0))) C) :=
  isWeakEquivalence_precomp_intN _
    (fun d => (toUnit_unique (𝟙 ((pointDiagram (k + 0)).obj d)) (toUnit _)) ▸
      isWeakEquivalence_id _) hK

/-- **Evaluation at the origin.** If restriction of spread configurations to the standard simplex
is a weak equivalence at each multi-index, evaluation at the origin of tangles of dimension zero
is a weak equivalence into Segal spaces with Kan levels. -/
theorem isWeakEquivalence_evOrigin (hres : ∀ K, IsWeakEquivalence (spreadRestrict (d := k + 0) K))
    (hS : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence (evOrigin k 0 C x) := by
  refine isWeakEquivalence_evOrigin_of_model (toPointDiagram _) (toLabelled k)
    (empty_toLabelled k) hK (isWeakEquivalence_precomp_toPointDiagram hK)
    (Bridge.isWeakEquivalence_precomp (fun K => ?_) hK) x ?_
  · exact (isWeakEquivalence_toSpreadHom K.unop).comp (hres K.unop)
  · have h := isWeakEquivalence_pointedOrigin (a := cellIndex (k + 0) k)
      (isLocal_fewSub_one (k + 0)) hS hK
      (fun i : Fin (k + 0) => CubeBoundary.cellIndex_len_of_lt i.isLt) x
    have e₀ : modelBoundary (toPointDiagram (IntN (k + 0))) = toPointDiagram _ :=
      NatTrans.ext (funext fun K => toUnit_unique _ _)
    have e₁ : modelPoint (toLabelled k) = originHom _ := desc_point_toLabelled k
    simpa only [e₀, e₁] using h

end TangleGeneral.DimensionZero
