import Canon.Topology.Knot.Braid.Group


namespace BraidGroup

def crossingBraid (m n : ℕ) : BraidGroup (m + n) :=
  ((List.finRange m).map fun j : Fin m =>
    ((List.finRange n).reverse.map fun k : Fin n =>
      sigma (n := m + n) (⟨j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ :
        Fin (m + n - 1))).prod).prod

end BraidGroup
