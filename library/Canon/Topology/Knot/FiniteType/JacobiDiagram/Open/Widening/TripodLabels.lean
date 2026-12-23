import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open


namespace JacobiDiagram.OpenWidening.TripodLabels

open JacobiDiagram

def mixedLabels : Fin 3 → Fin 3 := ![0, 0, 1]

theorem tripod_mixedLabels :
    (tripod mixedLabels).legs = {.leg 0 0, .leg 0 1, .leg 1 2} ∧
      (tripod mixedLabels).pair (.inner 0 2) = .leg 1 2 ∧ (tripod mixedLabels).degree = 2 := by
  refine ⟨by decide, by decide, by decide⟩

theorem mixedLabels_not_constant_not_id :
    ¬ (∀ i j, mixedLabels i = mixedLabels j) ∧ mixedLabels ≠ id := by
  refine ⟨by decide, by decide⟩

theorem tripod_printed_cases :
    (tripod fun _ : Fin 3 => ()).legs.card = 3 ∧ (tripod (id : Fin 3 → Fin 3)).legs.card = 3 ∧
      (tripod (id : Fin 3 → Fin 3)).degree = 2 := by
  refine ⟨by decide, by decide, by decide⟩

end JacobiDiagram.OpenWidening.TripodLabels
