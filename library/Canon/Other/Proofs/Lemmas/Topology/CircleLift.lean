import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of maps to the circle

A map of a simply connected space to the circle lifts through `t ↦ exp (2πit)`.
-/

noncomputable section

namespace Canon

/-- A continuous map from a simply connected space to the circle is the exponential of `2π` times a
real function. -/
theorem exists_circleExp_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → Circle} (hf : Continuous f) (x₀ : X) :
    ∃ L : X → ℝ, Continuous L ∧ ∀ x, Circle.exp (2 * Real.pi * L x) = f x := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (f x₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ x₀ s hs
  refine ⟨fun x => L x / (2 * Real.pi), L.continuous.div_const _, fun x => ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)]
  exact congrFun hL x

end Canon

end
