import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open


namespace JacobiDiagram.OpenWidening.WheelOdd

open JacobiDiagram

theorem wheel_three_odd :
    (wheel 3).degree = 3 ∧ (wheel 3).legs.card = 3 ∧ ¬ Even 3 := by
  refine ⟨by decide, by decide, by decide⟩

theorem wheel_two_even :
    Even 2 ∧ (wheel 2).degree = 2 ∧ (wheel 2).legs.card = 2 := by
  refine ⟨by decide, by decide, by decide⟩

end JacobiDiagram.OpenWidening.WheelOdd
