import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Lemmas.Tangle.Higher.Globular
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.HigherCat.KMonoidal

/-!
# Constancy of the continuous families of framed tangles

The diagram of continuous families of framed tangles inherits its behaviour at an index `0` from
the framed tangles: behind a `0` at any place it is essentially constant, and in the delooping
directions a level with an index `0` is weakly contractible.  So the diagram is
`(k-1)`-connected.

## Main results

* `TangleGeneral.Continuous.isEssentiallyConstant_freeze_diagram`
* `TangleGeneral.Continuous.isJConnected_diagram`
-/

open CategoryTheory Simplicial Opposite HigherCat
open TangleGeneral.Labels (labelModel baseMap)

noncomputable section

namespace TangleGeneral.Continuous

variable (k n : ℕ)

/-- Behind an index `0` the continuous families of framed tangles are essentially constant in
the later directions. -/
theorem isEssentiallyConstant_freeze_diagram (i : Fin (k + n))
    (K : Fin (k + n) → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i K).op ⋙ (labelModel (baseMap 0 k n)).diagram) := by
  intro x
  let τ := Functor.whiskerLeft (freezeFunctor i K).op (tangToDiagram k n)
  have hτ : ∀ y, IsWeakEquivalence (τ.app y) := fun y ↦ isWeakEquivalence_tangToDiagram _
  refine IsWeakEquivalence.of_comp_left (hτ (op (zeroIndex (k + n)))) ?_
  rw [← τ.naturality]
  exact (HigherTangle.Tang.isEssentiallyConstant_freeze 0 k n i K x).comp (hτ _)

/-- A level with an index `0` in a delooping direction is weakly contractible. -/
theorem isWeakEquivalence_toUnit_diagram (K : (Fin (k + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (k + n)) (hi : (i : ℕ) < k) (hK : (K.unop i).len = 0) :
    IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((labelModel (baseMap 0 k n)).diagram.obj K)) := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_tangToDiagram K) ?_
  rw [Subsingleton.elim ((tangToDiagram k n).app K ≫ _) (CartesianMonoidalCategory.toUnit _)]
  exact HigherTangle.Tang.isWeakEquivalence_toUnit_of_len_eq_zero K i hi hK

/-- The continuous families of framed tangles are `(k-1)`-connected. -/
theorem isJConnected_diagram (j : ℕ) (hj : j + 1 = k) :
    IsJConnected j (labelModel (baseMap 0 k n)).diagram :=
  fun i hi K ↦ isWeakEquivalence_toUnit_diagram k n _ i (by omega) (by simp [freezeFunctor])

end TangleGeneral.Continuous
