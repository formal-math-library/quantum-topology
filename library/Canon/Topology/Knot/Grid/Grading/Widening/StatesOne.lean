import Canon.Topology.Knot.Grid.Grading

example : IsEmpty (GridDiagram 1) ∧ Grid.statePoints (1 : Equiv.Perm (Fin 1)) = {(0, 0)} :=
  ⟨⟨fun G => G.ne 0 (Subsingleton.elim _ _)⟩, by decide +kernel⟩
