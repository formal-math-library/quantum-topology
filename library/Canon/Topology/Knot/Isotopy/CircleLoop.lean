import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

open Real

noncomputable def ContinuousMap.circleLoop {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) :
    Path (γ 1) (γ 1) where
  toFun t := γ (Circle.exp (2 * π * t))
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  target' := by simp only [Set.Icc.coe_one, mul_one, Circle.exp_two_pi]
