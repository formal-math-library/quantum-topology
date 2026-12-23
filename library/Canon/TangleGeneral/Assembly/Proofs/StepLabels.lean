import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.Labels.Proofs.Contractible
import Canon.TangleGeneral.Slices.Proofs.Setting
import Canon.TangleGeneral.Targets.Proofs.Restriction
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Labelled tangles of one dimension less in a target

When evaluation at the origin is a weak equivalence for every target in dimension `n`, theories in
the truncation of a target in dimension `n + 1` on tangles with labels in the paths over a
contractible space are the values at one labelled point.

## Main results

* `TangleGeneral.EvOriginEquivalence.isWeakEquivalence_evLabel_truncation`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + n + 1)}

/-- **Contractible labels in the truncation of a target**: evaluation at a labelled point is a
weak equivalence. -/
theorem EvOriginEquivalence.isWeakEquivalence_evLabel_truncation (h : EvOriginEquivalence k n)
    (hC : IsTangleTarget k C) {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    {π : C(X, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))}
    (z : Labels.PathSpace π) (hz : Labels.pathStart π z = basePoint 0 k n) (x : C.Obj) :
    HigherCat.IsWeakEquivalence (Labels.evLabel (Labels.pathStart π) z hz
      ((NUpleSimplicialSpace.truncation (k + n) 1).obj C) (truncationBase C x)) :=
  have hT := IsTangleTarget.truncation (k := k) (m := k + n) hC
  Labels.isWeakEquivalence_evLabel_of_contractible
    (C := (NUpleSimplicialSpace.truncation (k + n) 1).obj C)
    (fun d ↦ hT.kanComplex d.unop) (h _ hT (truncationBase C x)) z hz

end TangleGeneral
