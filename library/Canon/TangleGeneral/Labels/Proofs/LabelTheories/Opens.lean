import Canon.TangleGeneral.Labels.Proofs.Excision.Opens
import Canon.TangleGeneral.Labels.Proofs.Exhaustion.Opens
import Canon.TangleGeneral.Labels.Proofs.LabelTheories

/-!
# The theories on open pieces of labels are excisive

Excision for two open sets makes the union of two pieces local and exhaustion that of an increasing
sequence of pieces, so the pointed maps out of the tangles with labels over the pieces form an
excisive presheaf.

## Main results

* `TangleGeneral.Labels.isExcisive_labelTheories_opens`.
-/

open CategoryTheory Simplicial Opposite TopologicalSpace HigherCat
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {e n : ℕ} {X : Type} [TopologicalSpace X]
  (π : C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))))

/-- **Excision.** For a complete theory the theories on open pieces form an excisive presheaf. -/
theorem isExcisive_labelTheories_opens {C : NUpleSimplicialSpace.{0} (e + n)}
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C) (x : C.Obj) :
    IsExcisive (labelTheories π C x) := by
  refine isExcisive_labelTheories π x hK hS
    (fun U V ↦ isLocal_homOfLE_union_labelSub π U.2 V.2) fun U hU ↦ ?_
  have key : ∀ (W : Set X) (h : Sub.iUnion (fun m ↦ openSub π (U m)) ≤
      labelSub (pathStart π) (pathLabels π W)), (⋃ m, (U m : Set X)) = W →
        Local.IsLocal (Sub.homOfLE h) := by
    rintro _ h rfl
    exact isLocal_homOfLE_iUnion_labelSub π (fun m ↦ (U m).2)
      (fun i j ↦ ⟨max i j, hU (le_max_left i j), hU (le_max_right i j)⟩)
  exact key _ _ (Opens.coe_iSup U).symm

end TangleGeneral.Labels
