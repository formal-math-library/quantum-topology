import Canon.Topology.Knot.Grid.Grading

example : ¬ (({0} : Finset (Fin 2)) < {1}) ∧ ¬ (({1} : Finset (Fin 2)) < {0}) ∧
    Grid.countI ({(∅, ∅)} : Finset (Finset (Fin 2) × Finset (Fin 2)))
      {(({0} : Finset (Fin 2)), ({0} : Finset (Fin 2))), ({1}, {1})} = 2 := by
  decide +kernel
